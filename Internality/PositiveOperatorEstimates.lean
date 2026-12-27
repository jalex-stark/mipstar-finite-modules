/- Gao–Yu–Zhi, ThomGame/Analysis/PositiveOperatorEstimates.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Internality.WOTCompat

/-!
# Positive operator estimates and weak closedness of order

The quadratic form of a positive operator controls the squared norm of
its action. The actual Loewner positive cone is weak operator closed.
-/

@[expose] public section
namespace MIPStar.Connes.AltInternality

unseal ContinuousLinearMapWOT

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem operator_re_inner_mono {A B : H →L[ℂ] H} (hAB : A ≤ B) (x : H) :
    (inner ℂ x (A x)).re ≤ (inner ℂ x (B x)).re := by
  have h := ((ContinuousLinearMap.le_def _ _).mp hAB).re_inner_nonneg_right x
  simpa only [ContinuousLinearMap.sub_apply, inner_sub_right, map_sub, RCLike.re_to_complex, sub_nonneg] using h

variable [CompleteSpace H]

theorem positive_operator_sq_le (A : H →L[ℂ] H) (hA : 0 ≤ A)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ‖A‖ ≤ K) : A * A ≤ K • A := by
  have hle : A ≤ algebraMap ℝ (H →L[ℂ] H) K :=
    (CStarAlgebra.norm_le_iff_le_algebraMap A hK hA).mp hbound
  have hc : Commute A (algebraMap ℝ (H →L[ℂ] H) K - A) :=
    (Algebra.commute_algebraMap_right K A).sub_right (Commute.refl A)
  have hp := Commute.mul_nonneg hA (sub_nonneg.mpr hle) hc
  rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at hp
  exact sub_nonneg.mp hp

theorem positive_operator_apply_norm_sq_le (A : H →L[ℂ] H) (hA : 0 ≤ A)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ‖A‖ ≤ K) (x : H) :
    ‖A x‖ ^ 2 ≤ K * (inner ℂ x (A x)).re := by
  have h := operator_re_inner_mono (positive_operator_sq_le A hA K hK hbound) x
  have hs := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hA).inner_left_eq_inner_right x (A x)
  rw [ContinuousLinearMap.mul_apply, ← hs, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, inner_smul_right] at h
  have hh : (inner ℂ (A x) (A x)).re = ‖A x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (A x)
  simpa only [hh, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

theorem wot_nonneg_iff (T : H →WOT[ℂ] H) :
    0 ≤ (wotToCLM T) ↔ star T = T ∧ ∀ x : H, 0 ≤ (inner ℂ x (T x)).re := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨congrArg wotOfCLM hs.star_eq, ?_⟩
    intro x
    simpa only [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm, RCLike.re_to_complex,
      wotToCLM_apply] using hp x
  · rintro ⟨hs, hp⟩
    refine ⟨congrArg wotToCLM hs, ?_⟩
    intro x
    simpa only [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm, RCLike.re_to_complex,
      wotToCLM_apply] using hp x

theorem wot_nonneg_isClosed : IsClosed {T : H →WOT[ℂ] H | 0 ≤ (wotToCLM T)} := by
  simp_rw [wot_nonneg_iff]
  change IsClosed ({T : H →WOT[ℂ] H | star T = T} ∩ {T | ∀ x : H, 0 ≤ (inner ℂ x (T x)).re})
  refine (isClosed_eq continuous_star continuous_id).inter ?_
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun x => ?_
  exact isClosed_le continuous_const (Complex.continuous_re.comp
    (ContinuousLinearMapWOT.continuous_dual_apply x (innerSL ℂ x)))

theorem wot_le_isClosed (A : H →L[ℂ] H) :
    IsClosed {T : H →WOT[ℂ] H | A ≤ (wotToCLM T)} := by
  convert (wot_nonneg_isClosed (H := H)).preimage
    (continuous_id.sub (continuous_const (y := wotOfCLM A))) using 1
  ext T
  change A ≤ (wotToCLM T) ↔ 0 ≤ (wotToCLM T) - A
  exact sub_nonneg.symm

theorem wot_ge_isClosed (A : H →L[ℂ] H) :
    IsClosed {T : H →WOT[ℂ] H | (wotToCLM T) ≤ A} := by
  convert (wot_nonneg_isClosed (H := H)).preimage
    ((continuous_const (y := wotOfCLM A)).sub continuous_id) using 1
  ext T
  change (wotToCLM T) ≤ A ↔ 0 ≤ A - (wotToCLM T)
  exact sub_nonneg.symm

end MIPStar.Connes.AltInternality
