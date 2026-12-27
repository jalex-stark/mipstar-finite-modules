import Support.VanishPolar
import Support.VanishTests

/-! From vanishing context and comparison errors to finite unitary
assignments. The conclusion uses the original dimensions and one
assignment for all equations. For a fixed finite system it covers
arbitrarily varying sampling weights. -/
noncomputable section
namespace Vanish.Probe
open Filter Gadget MIPStar.Connes.AltPort Finset
open scoped Topology
variable {ι A L E : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}
    {c : Context f d A} {v : A → Site} {X : Site → Limit f d}

structure Tests (q : E → Equation L) (c : Context f d A) (v : A → Site)
    (X : Site → Limit f d) (U : L → Site → Site → Limit f d) : Prop where
  zero : X 0 = c.val (fun _ => false)
  tripleX : triple A false (X east) (X north) (X both)
  translations : ∀ s, s ≠ 0 → matchAt c v s (X s)
  slots : ∀ l i j, i ≠ j → matchAt c v (i+j) (U l i j)
  right : ∀ l i j k, i ≠ j → j ≠ k → i ≠ k → tri c v false i j k (U l i j) (X (j+k)) (U l i k)
  left : ∀ l i j k, i ≠ j → j ≠ k → i ≠ k → tri c v false i j k (X (i+j)) (U l j k) (U l i k)
  tests : ∀ e, tri c v (q e).neg 0 east north
    (Term.edge X U 0 east (q e).x) (Term.edge X U east north (q e).y)
    (Term.edge X U 0 north (q e).z)

theorem Tests.read {q : E → Equation L} {U : L → Site → Site → Limit f d}
    (h : Tests q c v X U) : Checks q (c.coordinates v) X U := by
  refine ⟨⟨h.zero.trans (c.constant false),h.tripleX.read,
    fun s hs => (h.translations s hs).read⟩,fun l => ?_,fun e =>
    (h.tests e).read (by decide) (by decide) (by decide)⟩
  exact ⟨fun i j ij => (h.slots l i j ij).read,
    fun i j k a b g => (h.right l i j k a b g).read a b g,
    fun i j k a b g => (h.left l i j k a b g).read a b g⟩

variable (q : E → Word.Equality L)
    {U : Word.Label (Word.Equality.toWord q) → Site → Site → Limit f d}
    (h : Tests (Word.split (Word.Equality.toWord q)) c v X U)
include h

theorem extract :
    ∃ V : L → ∀ i, UnitaryMatrix (d i), ∀ e, Small f d (Words.error d V q e) :=
  recover q h.read

theorem weighted [Fintype E] :
    ∃ V : L → ∀ i, UnitaryMatrix (d i), ∀ w : ι → E → ℝ,
      (∀ i e, 0 ≤ w i e) → (∀ i e, w i e ≤ 1) →
      Tendsto (fun i => ∑ e, w i e * (Sec7.matrixTrace (Fin (d i))).Q
        (Words.error d V q e i)) f.1 (𝓝 0) := by
  obtain ⟨V,hV⟩ := extract q h
  refine ⟨V,fun w hw hu => ?_⟩
  have step (e : E) : Tendsto (fun i => w i e * (Sec7.matrixTrace (Fin (d i))).Q
      (Words.error d V q e i)) f.1 (𝓝 0) := by
    simp_rw [← Slice.normalized]
    refine squeeze_zero (fun i => mul_nonneg (hw i e) (sq_nonneg _))
      (fun i => mul_le_of_le_one_left (sq_nonneg _) (hu i e)) ?_
    have k := hV e
    unfold Small at k
    simpa only [zero_pow (by decide : 2 ≠ 0)] using k.limit.pow 2
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun e _ => step e)

end Vanish.Probe
