import Support.Sec7.TestRates
import Support.Sec7.PartitionRates

/-!
# Section 7, from matrix tests to an expanding piece

Both fixed quotient identities and the two consequences of internality
are inputs. There is no finite-gap, atom, rounding, permutation, partition,
or small-error budget hypothesis. The test family may change at every
coordinate. We conclude in counting measure on one invariant set.
-/
noncomputable section
namespace Sec7.Outcome
open Finset Filter Topology TestBridge Geometry Prepared
open BinTransport (letters)
open Decompose (expansionRate coeff tailCost)

variable {ι Λ H I J N : Type*} {V C B D S : Type} {X : ι → Type} {Y : ι → D → Type}
    [Add V] [Zero V] [Fintype Λ] [Fintype V] [Fintype C] [Fintype B] [Fintype D]
    [Fintype S] [Nonempty S] [Fintype I] [Nonempty I] [Fintype J] [Fintype N]
    [∀ i, Fintype (X i)] [∀ i d, Fintype (Y i d)]
    {m : ι → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]
    {f : Filter ι} {k : ι → ℕ} {e ε : ι → ℝ}
    {R : Set (FreeGroup H)} {κ μ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}
local notation "M" i => Matrix (m i) (m i) ℂ
local notation "T" i => matrixTrace (m i)

omit [Fintype S] in
lemma expansion_pos (G : Type) [Fintype G] [Nonempty G] {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 < expansionRate G x := by
  have h : Real.sqrt (1-x) < 1 := by
    rw [Real.sqrt_lt (sub_nonneg.mpr hx') zero_le_one, one_pow]
    exact sub_lt_self _ hx
  have hh := sub_pos.mpr h
  unfold expansionRate Decompose.degree
  positivity

set_option maxHeartbeats 1600000 in
theorem transfer_to_piece
    (hn : Tendsto k f atTop) (he : ∀ i, 0 ≤ e i) (hr : Smooth.Rapid f k e)
    (A : ∀ i, StarSubalgebra ℂ (M i)) (g : I → FreeGroup H)
    (W : ∀ i, FreeGroup H →* M i) (hW : ∀ i w, Un (W i w))
    (σ : Equiv.Perm I) (hs : ∀ j, g (σ j) = (g j)⁻¹)
    (hz : Certificate.SOS R (Certificate.lazyD g) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hrel : ∀ i w, w ∈ R → (T i).Q (W i w - 1) ≤ (e i)^2)
    (lift : Lifts f A (fun i j => W i (g j)))
    (inc : CentralInLimit A (fun i j => W i (g j)) f)
    (u : ∀ i, S → M i) (hu : ∀ i s, Un (u i s))
    (l₀ : ℕ) (hε : Tendsto ε f (𝓝 0))
    (forward : ∀ i s, Normalizes (fun j => W i (g j)) (u i s) l₀ (ε i))
    (back : ∀ i s, Normalizes (fun j => W i (g j)) (star (u i s)) l₀ (ε i))
    (rel : Λ → List (S ⊕ S))
    {y : N → MonoidAlgebra ℝ (PresentedGroup (presentation rel))}
    (hy : Certificate.SOS (presentation rel) (Certificate.lazyD (Decompose.signed S)) μ y)
    (hm : 0 < μ) (hm' : μ ≤ 1)
    (hL : ∀ l, Tendsto (fun i => (T i).Q (word (letters (u i)) (rel l) - 1)) f (𝓝 0))
    (F : ∀ i, Tuple.Data V C B D (X i) (S ⊕ S) (Y i))
    (w : ∀ i, X i × V → List I) (p : ℕ)
    (hp : ∀ i, Fintype.card (X i × V) ≤ k i ^ p)
    (hl : ∀ i j, (w i j).length ≤ k i ^ p)
    (hcount : ∀ i j, Fintype.card (Tuple.Instances (X i) (Y i)
      (j : Tuple.Index V C B D)) ≤ k i ^ p)
    (full : ∀ i, X i) (flip : ∀ i, M i) (hflip : ∀ i, Un (flip i)) :
    let U := fun i j => W i (g j)
    let Z := fun i j => word (U i) (w i j)
    (∀ i j, cost (T i) (U i) (Z i j) ≤ e i ∧ (T i).Q (Z i j * Z i j - 1) ≤ e i) →
    (∀ i j x, (T i).Q
      (matrix (Z i) (letters (u i)) (Tuple.lhs (F i) j) x -
       matrix (Z i) (letters (u i)) (Tuple.rhs (F i) j) x) ≤ e i) →
    (∀ i x, Z i (x,0) = 1) →
    Tendsto (fun i => let a := Z i (full i, (F i).first)
      (T i).Q (flip i * a * star (flip i) + a)) f (𝓝 0) →
    0 < expansionRate S μ ∧
    ∃ ξ η δ : ι → ℝ, Tendsto ξ f (𝓝 0) ∧ Tendsto η f (𝓝 0) ∧ Tendsto δ f (𝓝 0) ∧
      ∀ᶠ i in f, Piece (F i) (full i) rel (expansionRate S μ) (ξ i) (η i) (δ i) := by
  classical
  intro U Z tests tuple zero anti
  obtain ⟨hd,ht,r₂,hr₂,hatoms⟩ :=
    MatrixHeat.simultaneous.{0,0} g A W hW σ hs hz hk hk' hn he hr hrel lift inc w p hp hl tests
  let c := heatConstant κ
  let a := fun i => 10 * (slack (A i) (U i) c +
    c * normalCost I l₀ (ε i) (initialError (A i) (U i)))
  let err := fun i l => (T i).Q (word (letters (u i)) (rel l) - 1)
  obtain ⟨d,ξ,K,hdp,hξp,_,_,hξ,_,hexp,_,_,_,_,hexc,himp⟩ :=
    PartitionRates.vanishing (testError := err) I l₀ c rel (presentation rel)
      y hm hm' hn hd hε ht hL
  let r := fun i => BinTransport.budget (fun _ : S => a i) (fun _ => a i) (d i)
  let b := fun i => coeff (presentation rel) μ y (K i) * relCost (T i) (u i) rel (d i) (r i)
    + tailCost S μ (K i)
  let q := fun i => max (4 * (r i + Real.exp (d i) * b i)) (r₂ i)
  have hq : Tendsto q f (𝓝 0) := by simpa only [max_self] using himp.max hr₂
  have h1 := rel_zero rel u hq hL
  have h2 := tuple_zero F Z u hq p hcount hr he tuple
  refine ⟨expansion_pos S hm hm', ξ, fun i => Real.exp (d i) * relError rel (T i) (u i) (q i),
    fun i => Real.exp (d i) * tupleError (F i) (T i) (Z i) (u i) (q i),
    hξ, by simpa only [mul_zero] using hexp.mul h1, by simpa only [mul_zero] using hexp.mul h2, ?_⟩
  filter_upwards [hexp.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    hexc.eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num)),
    hq.eventually (gt_mem_nhds (show (0:ℝ) < 1/256 by norm_num)),
    anti.eventually (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))] with i hi hi' hi'' hai
  obtain ⟨_,α,fin,E,ha,_,hw⟩ := hatoms i
  haveI : Nonempty α := by
    by_contra! h
    have hzero := E.total
    rw [Fintype.sum_empty] at hzero
    exact zero_ne_one hzero
  have hc : 0 ≤ c := by unfold c heatConstant; positivity
  have hg : ∀ j, Un (U i j) := fun j => hW i (g j)
  obtain ⟨shift,π,hπ⟩ := normalized_permutations (A i) E (U i) ha hg (u i) (hu i)
    c _ _ hc (initial_le (A i) (U i) hg) l₀ (forward i) (back i) (d i) (hdp i)
  have prep := assemble rel hy hm hm' (K i) (ξ i) (hξp i) E (T i) (matrixTrace_one _)
    ha.pos (u i) (hu i) (d i) (r i) shift (hdp i) π hπ
  exact extract (F i) E (T i) (Z i) (u i) rel (d i) (b i) (r i) _ (ξ i) (r₂ i)
    hw prep (matrixTrace_star _) (matrixTrace_one _) (zero i) (full i) (flip i) (hflip i)
      (le_of_lt hai) (le_of_lt hi) (le_of_lt hi') (le_of_lt hi'')

end Sec7.Outcome
