import Support.SliceCut
import Support.SliceSign

/-!
# One normalized family of corner signs for a weighted test

The frame and mass observations adapt the local Connes/Cut/Round proof.
All weights apply before selection. One global family of exact signs
serves every polynomial in every sampled list.
-/
namespace Slice

open MIPStar.Connes.AltPort Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d k n : ℕ} {P : CMatrix d}

/-- Frobenius mass of a projection is the actual dimension of its range. -/
theorem mass_eq_rank (hP : IsStarProjection P) :
    rectHSNorm 1 P ^ 2 = (P.rank : ℝ) := by
  rw [← matrixTraceReal_gram, hP.isSelfAdjoint.isHermitian.eq, hP.isIdempotentElem.eq,
    matrixTraceReal_projection_rank 1 hP, Nat.cast_one, div_one]

theorem rank_ne_zero (hP : IsStarProjection P) (hne : P ≠ 0) : NeZero P.rank := by
  refine ⟨fun he => ?_⟩
  have hm := mass_eq_rank hP
  rw [he, Nat.cast_zero] at hm
  exact hne ((rectHSNorm_eq_zero_iff (by decide : 0 < 1) P).mp (eq_zero_of_pow_eq_zero hm))

theorem get_frame (hP : IsStarProjection P) :
    ∃ F : Matrix (Fin d) (Fin P.rank) ℂ, Fᴴ * F = 1 ∧ F * Fᴴ = P := by
  have hi := IsStarProjection.one (R := CMatrix P.rank)
  have hr : (1 : CMatrix P.rank).rank = P.rank := by rw [rank_one, Fintype.card_fin]
  exact exists_matrixPartialIsometry_of_rank_eq hi hP hr

theorem normalize [NeZero n] (X : Matrix (Fin d) (Fin n) ℂ) :
    rectHSNorm n X ^ 2 * n = rectHSNorm 1 X ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [rectHSNorm_sq, rectHSNorm_sq, Nat.cast_one, div_one, div_mul_cancel₀ _ hn.ne']

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def roundedCost (U : I → UnitaryMatrix d) (Z : J → CMatrix d)
    (w : I → ℝ) (b : J → ℝ) (F : Matrix (Fin d) (Fin n) ℂ) (W : I → UnitaryMatrix n) : ℝ :=
  (∑ i, w i * rectHSNorm n ((U i).val * F - F * (W i).val) ^ 2) +
    ∑ j, b j * rectHSNorm n (Z j * F) ^ 2

/-- Compression to the range loses no more than the boundary cost, even
when the compression has kernel. Each sign keeps its own pointwise bound. -/
theorem round_on [NeZero n] (U : I → UnitaryMatrix d) (Z : J → CMatrix d)
    (w : I → ℝ) (b : J → ℝ) (hU : ∀ i, (U i).val.IsHermitian) (hw : ∀ i, 0 ≤ w i)
    (hP : IsStarProjection P) {F : Matrix (Fin d) (Fin n) ℂ}
    (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = P) :
    ∃ W : I → UnitaryMatrix n, (∀ i, (W i).val.IsHermitian) ∧
      (∀ i, rectHSNorm 1 ((U i).val * F - F * (W i).val) ^ 2 ≤
        rectHSNorm 1 (P * (U i).val - (U i).val * P) ^ 2) ∧
      roundedCost U Z w b F W * n ≤ cost U Z w b P := by
  choose W hHerm hBound using fun i => sign_on_frame 1 hP hFi hFf (U i) (hU i)
  refine ⟨W, hHerm, hBound, ?_⟩
  unfold roundedCost cost
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun j _ => ?_)
  · rw [mul_assoc, normalize]
    exact mul_le_mul_of_nonneg_left (hBound i) (hw i)
  · rw [mul_assoc, normalize, ← rectHSNorm_mul_frame_adjoint 1 hFi (Z j * F),
      Matrix.mul_assoc, hFf]

/-- The one-cut estimate for weighted signs and residuals. The mirror may be
any unitary. The residual inequality is exact under integration, so the
second weight family does not actually need a sign restriction. -/
theorem round (T : Matrix (Fin d) (Fin k) ℂ)
    (U : I → UnitaryMatrix d) (V : I → UnitaryMatrix k)
    (Z : J → CMatrix d) (w : I → ℝ) (b : J → ℝ)
    (hT : rectHSNorm 1 T = 1) (hU : ∀ i, (U i).val.IsHermitian)
    (hw : ∀ i, 0 ≤ w i) (_hb : ∀ j, 0 ≤ b j) :
    ∃ n : ℕ, 0 < n ∧ ∃ F : Matrix (Fin d) (Fin n) ℂ, Fᴴ * F = 1 ∧
      ∃ W : I → UnitaryMatrix n, (∀ i, (W i).val.IsHermitian) ∧
        (∑ i, w i * rectHSNorm n ((U i).val * F - F * (W i).val) ^ 2) +
          (∑ j, b j * rectHSNorm n (Z j * F) ^ 2) ≤
        (∑ i, w i * (2 * Real.sqrt 2 * rectHSNorm 1 ((U i).val * T - T * (V i).val))) +
          ∑ j, b j * rectHSNorm 1 (Z j * T) ^ 2 := by
  obtain ⟨_, _, P, _, hne, hP, hcost⟩ := cut T U V Z w b hT hw
  letI := rank_ne_zero hP hne
  have hn := Nat.pos_of_ne_zero (NeZero.ne P.rank)
  obtain ⟨F, hFi, hFf⟩ := get_frame hP
  obtain ⟨W, hW, _, he⟩ := round_on U Z w b hU hw hP hFi hFf
  refine ⟨P.rank, hn, F, hFi, W, hW, ?_⟩
  rw [mass_eq_rank hP] at hcost
  exact (mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn)).mp (he.trans hcost)


end Slice
