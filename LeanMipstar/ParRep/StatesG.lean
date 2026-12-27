import LeanMipstar.ParRep.Setup
import LeanMipstar.ParRep.States

/-!
# Section 3.3 operators for an anchored game (BVY lines 810–860)

Instantiates `BVYStates.mixOp` with the noisy channel of `Setup.lean`:
`A_{⊥/x} = η A_⊥ + (1 - η) A_x` is the average of `A_{x'}` over the noisy question
`x' ∼ noisy α x₀ x` (`mixOp_eq_avgOp_noisy`), and proves `eq:states-operators-3a/3b`
in the Loewner order and `eq:gamma-def-3` for the probabilities.
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVYStatesG

open BVYStates

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- BVY `eq:states-operators-3` (line 836), read through the noisy question: averaging
`A_{x'}` over `x' ∼ noisy α x₀ x` gives `A_{⊥/x} = η A_⊥ + (1 - η) A_x`, `η = α/2`.
(Stated for `x ≠ x₀`; for `x = x₀` both sides are `A_⊥`.) -/
theorem mixOp_eq_avgOp_noisy (α : ℝ) (x₀ x : Z) (A : Z → Matrix ι ι ℂ) :
    avgOp (Game.noisy α x₀ x) A = mixOp (Game.eta α) (A x₀) (A x) := by
  simp only [avgOp, mixOp, Game.noisy, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_comm]

/-- `∑_{x'} noisy α x₀ x x' · g x' = η g(⊥) + (1-η) g(x)`: the scalar form used for
BVY `eq:gamma-def-3` (line 868), `γ_{⊥/x,y}² = η γ_{⊥,y}² + (1-η) γ_{x,y}²` read as
conditional probabilities. -/
theorem sum_noisy_mul (α : ℝ) (x₀ x : Z) (g : Z → ℝ) :
    ∑ z, Game.noisy α x₀ x z * g z = Game.eta α * g x₀ + (1 - Game.eta α) * g x := by
  simp only [Game.noisy, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- BVY `eq:states-operators-3a` (line 840): `A_⊥ ≤ η⁻¹ A_{⊥/x}`. -/
theorem states_operators_3a {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {P Q : Matrix ι ι ℂ}
    (hQ : Q.PosSemidef) : P ≤ ((η⁻¹ : ℝ) : ℂ) • mixOp η P Q := by
  rw [Matrix.le_iff]
  have h : ((η⁻¹ : ℝ) : ℂ) • mixOp η P Q - P = (((1 - η) / η : ℝ) : ℂ) • Q := by
    have hη : (η : ℂ) ≠ 0 := by exact_mod_cast hη0.ne'
    simp only [mixOp, smul_add, smul_smul, ← Complex.ofReal_mul]
    rw [inv_mul_cancel₀ hη0.ne', Complex.ofReal_one, one_smul, add_sub_cancel_left,
      div_eq_inv_mul]
  rw [h]
  exact hQ.smul (by exact_mod_cast div_nonneg (by linarith) hη0.le)

/-- BVY `eq:states-operators-3b` (line 841): `A_x ≤ (1 - η)⁻¹ A_{⊥/x}`. -/
theorem states_operators_3b {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {P Q : Matrix ι ι ℂ}
    (hP : P.PosSemidef) : Q ≤ (((1 - η)⁻¹ : ℝ) : ℂ) • mixOp η P Q := by
  rw [Matrix.le_iff]
  have h1 : (1 - η) ≠ 0 := by linarith
  have h : (((1 - η)⁻¹ : ℝ) : ℂ) • mixOp η P Q - Q = ((η / (1 - η) : ℝ) : ℂ) • P := by
    simp only [mixOp, smul_add, smul_smul, ← Complex.ofReal_mul]
    rw [inv_mul_cancel₀ h1, Complex.ofReal_one, one_smul, add_sub_cancel_right,
      div_eq_inv_mul]
  rw [h]
  exact hP.smul (by exact_mod_cast div_nonneg hη0 (by linarith))

end BVYStatesG

end MIPStar
