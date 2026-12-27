import FiniteModules.Compact
import Support.RootProject

/-! The two uses of relations have different finiteness requirements.
Projection needs a fixed finite sublist. The algebra may use every
relation in the limiting action. Extract the extra finite tests only
after proving this implication. -/
noncomputable section
namespace FiniteModules.Suffix
open Filter Topology Sec7 Sec7.Decompose Sec5 Sec5.Selected Improve.Bit.Canonical
variable {m : ℕ} {S O Ω : Type} [Fintype S] [Finite O]
    (a : Index m) (eqs : O → List S × Option (List S))

def Adequate {l : ℕ} (p : Fin l → List (Symbols m S)) : Prop :=
  ∃ (μ : ℝ) (Z : Type) (_ : Fintype Z)
    (u : Z → MonoidAlgebra ℝ (PresentedGroup (Prepared.presentation p))),
    0 < μ ∧ μ ≤ 1 ∧
    Certificate.SOS (Prepared.presentation p) (Certificate.lazyD (signed (Letter m S))) μ u ∧
    Enough a eqs (expansionRate (Letter m S) μ) p

variable (r : Ω → List (Symbols m S)) (s : Finset Ω)

abbrev part (i : ↥s) : List (Symbols m S) := r i.val

omit [Finite O] in
theorem sample_model [Nonempty (Letter m S)] [Nonempty (Base S a.base)]
    (orbit : Stabilizer.Orbit (test S a) (part r s))
    {μ ν t : ℝ} {J : Type} [Fintype J]
    {z : J → MonoidAlgebra ℝ (PresentedGroup (Prepared.presentation (part r s)))}
    (st : Certificate.SOS (Prepared.presentation (part r s))
      (Certificate.lazyD (Stabilizer.subgen (test S a))) ν z)
    (hm : 0 < μ) (hm' : μ ≤ 1) (hv : 0 < ν) (hv' : ν ≤ 1) (h₀ : 1 ≤ m)
    (ht₁ : 1 ≤ t * μ) (ht₂ : 1 ≤ t * ν)
    (sz : 72 * (16777216*t^4)^2 ≤ RankTail.N m)
    {ι : Type} {f : Filter ι}
    (alg : ∀ q : ι → Sample (Letter m S), (∀ i,
      Tendsto (fun j => Selected.moved (q j) r i) f (𝓝 0)) →
      Improve.Algebra f (test S a) input eqs q) :
    FiniteInput f (test S a) input r eqs (expansionRate (Letter m S) μ) := by
  obtain ⟨b,hb,hb',ha,hc⟩ := RankTail.choose_scale (Letter m S) hm hm' hv hv' ht₁ ht₂ sz
  intro q ξ hx expand hrel
  have hs (j : ↥s) : Tendsto (fun i => Selected.moved (q i) (part r s) j) f (𝓝 0) :=
    hrel j.val
  obtain ⟨η,hn,ht,hq⟩ := Stabilizer.projection (test S a) (part r s) q orbit h₀ st hv hv' hs
  choose K moves using fun i => (hq i).2
  have he := ht.const_mul (m:ℝ)
  rw [mul_zero] at he
  exact Improve.finite_data (fun i => Stabilizer.project (test S a) (q i) orbit.path ν) K h₀
    (Outcome.expansion_pos (Letter m S) hm hm') hb hb' (Stabilizer.cost_nn ν)
    (zero_le_one.trans (Stabilizer.routeCost_ge orbit.path)) ha hc hx he ht
    (fun i => mul_nonneg (Nat.cast_nonneg m) (hn i)) hn expand moves (fun i => (hq i).1)
    (alg q hrel)

theorem enlarge {μ : ℝ} {Z : Type} [Fintype Z]
    {u : Z → MonoidAlgebra ℝ (PresentedGroup (Prepared.presentation (part r s)))}
    (am : Certificate.SOS (Prepared.presentation (part r s))
      (Certificate.lazyD (signed (Letter m S))) μ u)
    (hm : 0 < μ) (hm' : μ ≤ 1)
    (model : FiniteInput (atTop : Filter (ℕ × Finset Ω)) (test S a) input r eqs
      (expansionRate (Letter m S) μ)) :
    ∃ (l : ℕ) (v : Fin l → Ω), Adequate a eqs (fun i => r (v i)) := by
  classical
  obtain ⟨t,ε,pos,ok⟩ := compact a eqs r _ model
  let d := s ∪ t
  let e := Fintype.equivFin (↥d)
  let v := fun i => (e.symm i).val
  have all (j : Ω) (hj : j ∈ d) : ∃ i, r (v i) = r j :=
    ⟨e ⟨j,hj⟩,by simp [v]⟩
  have more : Prepared.presentation (part r s) ⊆ Prepared.presentation (fun i => r (v i)) := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := all j.val (Finset.mem_union_left t j.property)
    exact ⟨i,congrArg Cells.raw hi⟩
  refine ⟨_,v,μ,Z,inferInstance,_,hm,hm',RootTable.certificate more am,?_⟩
  exact enough a eqs r _ pos ok _ fun j hj => all j (Finset.mem_union_right s hj)

end FiniteModules.Suffix
