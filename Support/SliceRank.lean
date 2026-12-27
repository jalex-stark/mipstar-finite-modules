import Support.SliceRound

/-! A strictly positive cut cannot increase the Schmidt rank.
The estimate therefore applies even when the local measurements have
first been dilated to larger matrix spaces. -/
namespace Slice

open MIPStar.Connes.AltPort Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d k : ℕ}

/-- The indicator used in a positive spectral cut vanishes at zero.
Factoring it through the original matrix gives range containment. -/
theorem cut_factor {A : CMatrix d} (hA : A.IsHermitian) {s : ℝ} (hs : 0 < s) :
    ∃ B : CMatrix d, matrixSquareSpectralCut A s = A * B := by
  refine ⟨cfc (fun t : ℝ => spectralStep s (t ^ 2) / t) A, ?_⟩
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hA.isSelfAdjoint
  conv_rhs => lhs; rw [← hid]
  rw [matrixSquareSpectralCut, ← cfc_mul _ _ A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro t _
  dsimp only
  by_cases ht : t = 0
  · simp [ht, spectralStep, not_le.mpr hs]
  exact (mul_div_cancel₀ _ ht).symm

theorem cut_rank (T : Matrix (Fin d) (Fin k) ℂ) {s : ℝ} (hs : 0 < s) :
    (matrixSquareSpectralCut (matrixRectAbs Tᴴ) s).rank ≤ T.rank := by
  have hA := matrixRectAbs_isHermitian Tᴴ
  obtain ⟨B, hB⟩ := cut_factor hA hs
  rw [hB]
  refine (rank_mul_le_left _ _).trans_eq ?_
  rw [← rank_conjTranspose_mul_self (matrixRectAbs Tᴴ), hA.eq,
    matrixRectAbs_mul_self, rank_conjTranspose_mul_self, rank_conjTranspose]

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The common rounded assignment has dimension at most the original
Schmidt rank, without any loss in the weighted estimate. -/
theorem round_rank (T : Matrix (Fin d) (Fin k) ℂ)
    (U : I → UnitaryMatrix d) (V : I → UnitaryMatrix k)
    (Z : J → CMatrix d) (w : I → ℝ) (b : J → ℝ)
    (hT : rectHSNorm 1 T = 1) (hU : ∀ i, (U i).val.IsHermitian)
    (hw : ∀ i, 0 ≤ w i) (_hb : ∀ j, 0 ≤ b j) :
    ∃ n : ℕ, 0 < n ∧ n ≤ T.rank ∧ ∃ F : Matrix (Fin d) (Fin n) ℂ, Fᴴ * F = 1 ∧
      ∃ W : I → UnitaryMatrix n, (∀ i, (W i).val.IsHermitian) ∧
        (∑ i, w i * rectHSNorm n ((U i).val * F - F * (W i).val) ^ 2) +
          (∑ j, b j * rectHSNorm n (Z j * F) ^ 2) ≤
        (∑ i, w i * (2 * Real.sqrt 2 * rectHSNorm 1 ((U i).val * T - T * (V i).val))) +
          ∑ j, b j * rectHSNorm 1 (Z j * T) ^ 2 := by
  obtain ⟨s, hs, P, heq, hne, hP, hcost⟩ := cut T U V Z w b hT hw
  letI := rank_ne_zero hP hne
  have hn := Nat.pos_of_ne_zero (NeZero.ne P.rank)
  obtain ⟨F, hFi, hFf⟩ := get_frame hP
  obtain ⟨W, hW, _, he⟩ := round_on U Z w b hU hw hP hFi hFf
  refine ⟨P.rank, hn, by rw [heq]; exact cut_rank T hs, F, hFi, W, hW, ?_⟩
  rw [mass_eq_rank hP] at hcost
  exact (mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn)).mp (he.trans hcost)


end Slice
