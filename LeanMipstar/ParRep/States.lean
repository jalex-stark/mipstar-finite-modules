import Mathlib

/-!
# Quantum states and operators (BVY, Section 3.4, lines 810–886)

Plain-matrix versions of the objects of `sec:states-operators`, written over an arbitrary
finite index of question tuples so that Section 4 can instantiate them with the conditional
laws `P_{X | Ω_{-i} = ω_{-i}, X_i = x}` built in `DepBreak.lean`.

* `margOp`: `A_x(a_C) = ∑_{a | a_C} A_x(a)` (`eq:states-operators-1`).
* `avgOp`: `A_{ω_{-i}, x}(a_C) = E_{X | ω_{-i}, x} A_X(a_C)` (`eq:states-operators-2`).
* `mixOp`: `A_{ω_{-i}, ⊥/x} = η A_{ω_{-i}, ⊥} + (1 - η) A_{ω_{-i}, x}` (`eq:states-operators-3`).
* `phiState`, `gammaN`, `phiTilde`: `eq:def-state-y`, `eq:def-gamma`, `eq:def-psitt`.
* `gammaN_sq`, `gammaN_avg`, `gammaN_mix`: `prop:gamma` (line 860).

To be identified later with `LeanMipstar/QInfo/`: `CFC.sqrt` (operator square root), the
vector norm `gammaN` (`‖·‖` on `ι → ℂ`), and `expect` (`⟨ψ| M |ψ⟩`).
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

namespace MIPStar

namespace BVYStates

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- `⟨ψ| M |ψ⟩`, real part. -/
noncomputable def expect (ψ : ιA × ιB → ℂ) (M : Matrix (ιA × ιB) (ιA × ιB) ℂ) : ℝ :=
  (star ψ ⬝ᵥ M *ᵥ ψ).re

/-- BVY `eq:states-operators-1`: the coarse-grained operator `A_x(a_C) = ∑_{a | a_C} A_x(a)`,
for any coarse-graining `π` of the answers (`π a = a_C` restricts `a` to `C`). -/
noncomputable def margOp {Ans Z : Type*} [Fintype Ans] [DecidableEq Z] (π : Ans → Z)
    (E : Ans → Matrix ιA ιA ℂ) (z : Z) : Matrix ιA ιA ℂ :=
  ∑ a with π a = z, E a

/-- BVY `eq:states-operators-2`: the average `E_{ξ ∼ p} F ξ` of an operator family under the
weights `p` (Section 4 takes `p = P_{X | Ω_{-i} = ω_{-i}, X_i = x}`). -/
noncomputable def avgOp {Ξ : Type*} [Fintype Ξ] {ι : Type*} [Fintype ι]
    (p : Ξ → ℝ) (F : Ξ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ ξ, ((p ξ : ℝ) : ℂ) • F ξ

/-- BVY `eq:states-operators-3`: `A_{⊥/x} = η A_⊥ + (1 - η) A_x`. -/
noncomputable def mixOp {ι : Type*} (η : ℝ) (P Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((η : ℝ) : ℂ) • P + ((1 - η : ℝ) : ℂ) • Q

/-- BVY `eq:def-state-y`: `|Φ⟩ = (S^{1/2} ⊗ T^{1/2}) |ψ⟩`. -/
noncomputable def phiState (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    ιA × ιB → ℂ :=
  (CFC.sqrt S ⊗ₖ CFC.sqrt T) *ᵥ ψ

/-- BVY `eq:def-gamma`: `γ = ‖Φ‖`. -/
noncomputable def gammaN (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) : ℝ :=
  √((star (phiState S T ψ) ⬝ᵥ phiState S T ψ).re)

/-- BVY `eq:def-psitt`: the normalised state `Φ̃ = γ⁻¹ Φ`. -/
noncomputable def phiTilde (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    ιA × ιB → ℂ :=
  ((gammaN S T ψ)⁻¹ : ℂ) • phiState S T ψ

/-- BVY `prop:gamma`, the computation in its proof (line 875):
`γ² = ⟨ψ| S ⊗ T |ψ⟩` for positive semidefinite `S`, `T`. -/
theorem gammaN_sq {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) (ψ : ιA × ιB → ℂ) :
    gammaN S T ψ ^ 2 = expect ψ (S ⊗ₖ T) := by
  have hSn : 0 ≤ S := hS.nonneg
  have hTn : 0 ≤ T := hT.nonneg
  set M := CFC.sqrt S ⊗ₖ CFC.sqrt T
  have hM : Mᴴ * M = S ⊗ₖ T := by
    have h1 : (CFC.sqrt S)ᴴ = CFC.sqrt S := (CFC.sqrt_nonneg S).posSemidef.1
    have h2 : (CFC.sqrt T)ᴴ = CFC.sqrt T := (CFC.sqrt_nonneg T).posSemidef.1
    rw [Matrix.conjTranspose_kronecker, h1, h2, ← Matrix.mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self S, CFC.sqrt_mul_sqrt_self T]
  have hd : star (phiState S T ψ) ⬝ᵥ phiState S T ψ = star ψ ⬝ᵥ (S ⊗ₖ T) *ᵥ ψ := by
    rw [phiState, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hM,
      ← Matrix.dotProduct_mulVec]
  have hnn : 0 ≤ (star (phiState S T ψ) ⬝ᵥ phiState S T ψ).re := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Pi.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    nlinarith [sq_nonneg (phiState S T ψ i).re, sq_nonneg (phiState S T ψ i).im]
  rw [gammaN, Real.sq_sqrt hnn, hd, expect]

theorem sum_kron {Ξ : Type*} [Fintype Ξ] (F : Ξ → Matrix ιA ιA ℂ) (G : Matrix ιB ιB ℂ) :
    (∑ ξ, F ξ) ⊗ₖ G = ∑ ξ, F ξ ⊗ₖ G := by
  ext i j; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum {Υ : Type*} [Fintype Υ] (F : Matrix ιA ιA ℂ) (G : Υ → Matrix ιB ιB ℂ) :
    F ⊗ₖ (∑ υ, G υ) = ∑ υ, F ⊗ₖ G υ := by
  ext i j; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- `⟨ψ| (E_p F) ⊗ (E_q G) |ψ⟩ = E_{p} E_{q} ⟨ψ| F ⊗ G |ψ⟩` (bilinearity). -/
theorem expect_avgOp {Ξ Υ : Type*} [Fintype Ξ] [Fintype Υ] (ψ : ιA × ιB → ℂ)
    (p : Ξ → ℝ) (q : Υ → ℝ) (F : Ξ → Matrix ιA ιA ℂ) (G : Υ → Matrix ιB ιB ℂ) :
    expect ψ (avgOp p F ⊗ₖ avgOp q G) =
      ∑ ξ, ∑ υ, p ξ * q υ * expect ψ (F ξ ⊗ₖ G υ) := by
  simp only [expect, avgOp, sum_kron, kron_sum, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, Complex.re_sum, smul_eq_mul]
  simp only [Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun υ _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_comm (q υ)]

/-- BVY `prop:gamma`, `eq:gamma-def-1` (line 864), in the form
`γ_{s,y}² = E_{X | ω_{-i}, s} E_{Y | ω_{-i}, y} ⟨ψ| A_X(a_C) ⊗ B_Y(b_C) |ψ⟩`, the expression the
paper's proof reaches before its last two lines (which identify it with a conditional
probability using `claim:abxy` and the conditional independence of `X`, `Y`). -/
theorem gammaN_avg {Ξ Υ : Type*} [Fintype Ξ] [Fintype Υ] (ψ : ιA × ιB → ℂ)
    (p : Ξ → ℝ) (q : Υ → ℝ) (hp : ∀ ξ, 0 ≤ p ξ) (hq : ∀ υ, 0 ≤ q υ)
    (F : Ξ → Matrix ιA ιA ℂ) (G : Υ → Matrix ιB ιB ℂ)
    (hF : ∀ ξ, (F ξ).PosSemidef) (hG : ∀ υ, (G υ).PosSemidef) :
    gammaN (avgOp p F) (avgOp q G) ψ =
      √(∑ ξ, ∑ υ, p ξ * q υ * expect ψ (F ξ ⊗ₖ G υ)) := by
  have hA : (avgOp p F).PosSemidef :=
    Matrix.posSemidef_sum _ fun ξ _ => (hF ξ).smul (by exact_mod_cast hp ξ)
  have hB : (avgOp q G).PosSemidef :=
    Matrix.posSemidef_sum _ fun υ _ => (hG υ).smul (by exact_mod_cast hq υ)
  rw [← expect_avgOp, ← gammaN_sq hA hB, Real.sqrt_sq (by rw [gammaN]; exact Real.sqrt_nonneg _)]

/-- BVY `prop:gamma`, `eq:gamma-def-2` (line 866): for `s = ⊥/x`,
`γ_{⊥/x, y}² = η γ_{⊥, y}² + (1 - η) γ_{x, y}²`. -/
theorem gammaN_mix_sq {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {P Q : Matrix ιA ιA ℂ}
    {T : Matrix ιB ιB ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hT : T.PosSemidef)
    (ψ : ιA × ιB → ℂ) :
    gammaN (mixOp η P Q) T ψ ^ 2 = η * gammaN P T ψ ^ 2 + (1 - η) * gammaN Q T ψ ^ 2 := by
  have hM : (mixOp η P Q).PosSemidef :=
    (hP.smul (by exact_mod_cast hη0)).add (hQ.smul (by exact_mod_cast sub_nonneg.2 hη1))
  rw [gammaN_sq hM hT, gammaN_sq hP hT, gammaN_sq hQ hT]
  simp only [expect, mixOp, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul]

end BVYStates

end MIPStar
