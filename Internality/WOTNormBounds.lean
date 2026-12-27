/- Gao–Yu–Zhi, ThomGame/Analysis/WOTNormBounds.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import Internality.WOTCompat

/-!
# Operator norm bounds are weak operator closed

The operator norm bound is characterized by real parts of matrix
coefficients between unit vectors. Each coefficient is WOT continuous.
-/

@[expose] public section
namespace MIPStar.Connes.AltInternality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem wot_norm_le_iff (T : H →WOT[ℂ] H) (K : ℝ) (hK : 0 ≤ K) :
    ‖(wotToCLM T)‖ ≤ K ↔ ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → (inner ℂ y (T x)).re ≤ K := by
  constructor
  · intro h x y hx hy
    calc
      (inner ℂ y (T x)).re ≤ ‖inner ℂ y (T x)‖ := Complex.re_le_norm _
      _ ≤ ‖y‖ * ‖T x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (K * ‖x‖) := mul_le_mul_of_nonneg_left
        (((wotToCLM T).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))) (norm_nonneg y)
      _ = K := by rw [hx, hy, one_mul, mul_one]
  · intro h
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hK
    intro x hx
    change ‖T x‖ ≤ K
    by_cases hzero : ‖T x‖ = 0
    · exact hzero.trans_le hK
    have hy : ‖(‖T x‖⁻¹ : ℝ) • T x‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ hzero]
    have he := h x _ hx hy
    have hre : (inner ℂ (T x) (T x)).re = ‖T x‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T x)
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre, sq, ← mul_assoc,
      inv_mul_cancel₀ hzero, one_mul] at he
    exact he

theorem wot_norm_ball_isClosed (K : ℝ) (hK : 0 ≤ K) :
    IsClosed {T : H →WOT[ℂ] H | ‖(wotToCLM T)‖ ≤ K} := by
  simp_rw [wot_norm_le_iff _ K hK, Set.setOf_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun _hx => isClosed_iInter fun _hy => ?_
  exact isClosed_le (Complex.continuous_re.comp
    (ContinuousLinearMapWOT.continuous_dual_apply x (innerSL ℂ y))) continuous_const

end MIPStar.Connes.AltInternality
