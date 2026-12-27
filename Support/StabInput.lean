import Support.StabProjection
import Support.ImproveSequence

/-! Connect the finite graph correction to the hypothesis of the conditional
matrix endpoint. No new analytic, table, or correction hypothesis is needed. -/
noncomputable section
open Filter Topology Sec7 Sec5 Sec5.Tables Sec5.Selected
namespace Stabilizer

variable {ι G C B D S O J : Type} {Λ : Type*} {m : ℕ}
    [Fintype C] [Fintype G] [Fintype B] [Nonempty B] [Fintype Λ] [Fintype J]
    (R : Rules (Vec m) C B D (G ⊕ G)) (rel : Λ → List (G ⊕ G))
    {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup (Prepared.presentation rel))}
    {f : Filter ι} {d : S → Fin m → D} {eqs : O → List S × Option (List S)}

/-- Inputs remaining after finite correction: fixed group geometry,
subgroup sum of squares, numerical rank inequalities, and the action on
good sequences from the purely algebraic calculation. -/
theorem finite_input (orbit : Orbit R rel) {h b : ℝ}
    (hz : Certificate.SOS (Prepared.presentation rel) (Certificate.lazyD (subgen R)) κ z)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hm : 1 ≤ m) (hh : 0 < h)
    (hb : 0 < b) (hb' : 72 ≤ RankTail.N m * b^2)
    (ha : RankTail.rate G h b ≤ 1/2)
    (hc : 6 * cost κ * RankTail.rate G h b ≤ 1/2)
    (algebra : ∀ q : ι → Sample G,
      (∀ l, Tendsto (fun i => Selected.moved (q i) rel l) f (𝓝 0)) →
      Improve.Algebra f R d eqs q) :
    FiniteInput f R d rel eqs h := by
  intro q ξ hx expand hrel
  obtain ⟨η,hn,ht,hq⟩ := projection R rel q orbit hm hz hk hk' hrel
  choose K moves using fun i => (hq i).2
  have he := ht.const_mul (m:ℝ)
  rw [mul_zero] at he
  exact Improve.finite_data (fun i => project R (q i) orbit.path κ) K hm hh hb hb'
    (cost_nn κ) (zero_le_one.trans (routeCost_ge orbit.path)) ha hc hx he ht
    (fun i => mul_nonneg (Nat.cast_nonneg m) (hn i)) hn expand moves (fun i => (hq i).1)
    (algebra q hrel)

end Stabilizer
