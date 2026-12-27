import LeanMipstar.QInfo.EntropyCQ

/-!
# Mutual information of classical-quantum states (BVY, Section 4.1)

* `mutualInfo_cqState`: `prop:mutual-information-classical` (BVY line 963).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The classical marginal of a classical-quantum state: `ρ^X = diag(P)`. -/
lemma traceB_cqState (P : X → ℝ) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, (ρ x).trace = 1) :
    traceB (cqState P ρ) = diagonal fun x => (P x : ℂ) := by
  ext x y
  simp only [traceB_apply, cqState_apply, diagonal_apply]
  split_ifs with h
  · subst h
    rw [← Finset.mul_sum]
    have := hρ x
    simp only [trace, diag] at this
    rw [this, mul_one]
  · simp

/-- The quantum marginal of a classical-quantum state: `ρ^E = ∑ₓ P(x) ρₓ`. -/
lemma traceA_cqState (P : X → ℝ) (ρ : X → Matrix ι ι ℂ) :
    traceA (cqState P ρ) = ∑ x, (P x : ℂ) • ρ x := by
  ext i j
  simp [traceA_apply, cqState_apply, Matrix.sum_apply]

/-- `diag(P) ⊗ M` is the classical-quantum state with constant blocks `M`. -/
lemma diagonal_kronecker_eq_cqState (P : X → ℝ) (M : Matrix ι ι ℂ) :
    (diagonal fun x => (P x : ℂ)) ⊗ₖ M = cqState P fun _ => M := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [kroneckerMap_apply, diagonal_apply, cqState_apply]
  split_ifs <;> simp

/-- `D(P‖P) = 0`. -/
lemma klDiv_self (P : X → ℝ) : klDiv P P = 0 := by
  unfold klDiv
  rw [if_pos fun x h => h]
  have : ∀ x, P x * Real.logb entLogBase (P x / P x) = 0 := by
    intro x
    by_cases h : P x = 0
    · simp [h]
    · rw [div_self h, Real.logb_one, mul_zero]
  simp [this]

/-- **`prop:mutual-information-classical`** (BVY line 963): for a classical-quantum state
`ρ^{XE} = ∑ₓ P(x)|x⟩⟨x| ⊗ ρₓ`, `I(X:E)_ρ = 𝔼_{x∼P} D(ρₓ ‖ ρ^E)` with `ρ^E = ∑ₓ P(x) ρₓ`. -/
theorem mutualInfo_cqState {P : X → ℝ} {ρ : X → Matrix ι ι ℂ} (hP : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (hρ : ∀ x, IsDensity (ρ x)) :
    mutualInfo (cqState P ρ) =
      ∑ x, (P x : EReal) * relEnt (ρ x) (∑ y, (P y : ℂ) • ρ y) := by
  have hE : IsDensity (∑ y, (P y : ℂ) • ρ y) :=
    IsDensity.sum (fun y _ => hP y) hP1 fun y _ => hρ y
  rw [mutualInfo, traceB_cqState P fun x => (hρ x).2, traceA_cqState,
    diagonal_kronecker_eq_cqState, relEnt_cqState hP hρ fun _ => hE, klDiv_self, zero_add]

end MIPStar.QInfo
