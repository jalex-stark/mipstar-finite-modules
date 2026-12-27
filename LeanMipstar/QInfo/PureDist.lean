import LeanMipstar.QInfo.TraceNorm

/-!
# Trace distance between pure states

`traceNorm_pureState_sub`: for unit vectors `ψ`, `φ`,
`‖ψψ* - φφ*‖₁ = 2 √(1 - |⟨ψ, φ⟩|²)`.
-/

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false

noncomputable section

namespace MIPStar.QInfo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rank-one product rule `|x⟩⟨y| |z⟩⟨w| = ⟨y, z⟩ |x⟩⟨w|`. -/
lemma vecMulVec_star_mul (x y z w : n → ℂ) :
    vecMulVec x (star y) * vecMulVec z (star w) = (star y ⬝ᵥ z) • vecMulVec x (star w) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

lemma star_dotProduct_swap (ψ φ : n → ℂ) : star φ ⬝ᵥ ψ = star (star ψ ⬝ᵥ φ) := by
  simp [dotProduct, star_sum, mul_comm]

/-- **Trace distance of pure states**: `‖ψψ* - φφ*‖₁ = 2 √(1 - |⟨ψ, φ⟩|²)` for unit vectors. -/
theorem traceNorm_pureState_sub {ψ φ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    traceNorm (pureState ψ - pureState φ) = 2 * √(1 - ‖star ψ ⬝ᵥ φ‖ ^ 2) := by
  set c := star ψ ⬝ᵥ φ with hc
  set D := pureState ψ - pureState φ with hD
  have hc' : star φ ⬝ᵥ ψ = star c := star_dotProduct_swap ψ φ
  have hcc : c * star c = (‖c‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  set E := vecMulVec ψ (star ψ) - c • vecMulVec ψ (star φ) - star c • vecMulVec φ (star ψ)
    + vecMulVec φ (star φ) with hE
  have hDD : D * D = E := by
    simp only [hD, pureState, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_star_mul, hψ, hφ, hc',
      one_smul, hE, ← hc]
    abel
  have hEE : E * E = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • E := by
    simp only [hE, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, vecMulVec_star_mul, hψ, hφ, hc', ← hc, smul_smul]
    push_cast
    rw [← hcc]
    module
  have hDh : star D = D := by
    simp [hD, star_eq_conjTranspose, conjTranspose_pureState]
  have htrE : E.trace = ((2 * (1 - ‖c‖ ^ 2) : ℝ) : ℂ) := by
    simp only [hE, trace_add, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul]
    rw [dotProduct_comm ψ, dotProduct_comm ψ, dotProduct_comm φ, dotProduct_comm φ, hψ, hφ, hc',
      ← hc]
    push_cast
    rw [← hcc]
    ring
  have hEpsd : E.PosSemidef := by
    rw [← hDD]
    have := posSemidef_conjTranspose_mul_self D
    rwa [← star_eq_conjTranspose, hDh] at this
  have hr : 0 ≤ 1 - ‖c‖ ^ 2 := by
    have := (Complex.nonneg_iff.1 hEpsd.trace_nonneg).1
    rw [htrE, Complex.ofReal_re] at this
    linarith
  rcases hr.lt_or_eq with hr | hr
  · set s := √(1 - ‖c‖ ^ 2)
    have hs : 0 < s := Real.sqrt_pos.2 hr
    have hss : s * s = 1 - ‖c‖ ^ 2 := Real.mul_self_sqrt hr.le
    have habs : CFC.abs D = ((s⁻¹ : ℝ) : ℂ) • E := by
      rw [CFC.abs]
      refine CFC.sqrt_unique ?_ ?_
      · rw [smul_mul_smul_comm, hEE, smul_smul, hDh, hDD, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← hss]
        rw [show s⁻¹ * s⁻¹ * (s * s) = 1 by field_simp, Complex.ofReal_one, one_smul]
      · exact (hEpsd.smul (by exact_mod_cast (inv_pos.2 hs).le)).nonneg
    rw [traceNorm, habs, trace_smul, htrE, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← hss]
    field_simp
  · have hE0 : E.trace = 0 := by rw [htrE, ← hr]; simp
    rw [hEpsd.trace_eq_zero_iff, ← hDD] at hE0
    have h0 : Dᴴ * D = 0 := by rw [← star_eq_conjTranspose, hDh]; exact hE0
    rw [conjTranspose_mul_self_eq_zero] at h0
    rw [h0, ← hr]
    simp

end MIPStar.QInfo

end
