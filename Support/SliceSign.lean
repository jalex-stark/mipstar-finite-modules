import Support.SliceFrames

/-!
# Round a compressed sign to an actual sign on the same corner

We choose +1 on the kernel. Using a self-adjoint completion ensures that
the construction preserves the involution condition exactly. The norm
comparison is sharp and still uses only the original boundary error.
-/
namespace Slice

open MIPStar.Connes.AltPort Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d n : ℕ}

theorem sign_commutes {A : CMatrix n} (hA : A.IsHermitian) :
    ∃ W : UnitaryMatrix n, W.val.IsHermitian ∧ W.val * A = matrixRectAbs A ∧
      ∀ X : CMatrix n, A * X = X * A → W.val * X = X * W.val := by
  let g : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  let S := cfc g A
  have hs : IsSelfAdjoint S := IsSelfAdjoint.cfc
  have hs2 : S * S = 1 := by
    rw [show S = cfc g A by rfl, ← cfc_mul _ _ A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    calc
      _ = cfc (fun _ : ℝ => (1 : ℝ)) A := by
        apply cfc_congr
        intro t _
        dsimp only [g]
        split_ifs <;> norm_num
      _ = 1 := cfc_const_one ℝ A hA.isSelfAdjoint
  have hu : S ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨by rw [hs.star_eq, hs2], by rw [hs.star_eq, hs2]⟩
  refine ⟨⟨S, hu⟩, hs.isHermitian, ?_, fun X hx => matrix_cfc_intertwine hA hA g X hx⟩
  change cfc g A * A = matrixRectAbs A
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hA.isSelfAdjoint
  conv_lhs => rhs; rw [← hid]
  rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), matrixRectAbs_eq_cfcAbs, CFC.abs_eq_cfc_norm A hA]
  apply cfc_congr
  intro t _
  dsimp only [g]
  rw [Real.norm_eq_abs]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

theorem sign {A : CMatrix n} (hA : A.IsHermitian) :
    ∃ W : UnitaryMatrix n, W.val.IsHermitian ∧ W.val * A = matrixRectAbs A := by
  obtain ⟨W, hW, ha, _⟩ := sign_commutes hA
  exact ⟨W, hW, ha⟩

/-- Squared error comparison for a single frame, valid for all
normalizations. The frame is independent of the input sign. -/
theorem sign_on_frame (r : ℕ) {P : CMatrix d} (hP : IsStarProjection P)
    {F : Matrix (Fin d) (Fin n) ℂ} (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = P)
    (U : UnitaryMatrix d) (hU : U.val.IsHermitian) :
    ∃ W : UnitaryMatrix n, W.val.IsHermitian ∧
      rectHSNorm r (U.val * F - F * W.val) ^ 2 ≤
        rectHSNorm r (P * U.val - U.val * P) ^ 2 := by
  let A := Fᴴ * (U.val * F)
  have hA : A.IsHermitian := by
    change Aᴴ = A
    simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, hU.eq, Matrix.mul_assoc]
  obtain ⟨W, hW, hWA⟩ := sign hA
  have hu : U.valᴴ * U.val = 1 := U.prop.1
  have hv : U.val * U.valᴴ = 1 := U.prop.2
  have hw : W.valᴴ * W.val = 1 := W.prop.1
  have hp := hP.isSelfAdjoint.isHermitian.eq
  have hi := hP.isIdempotentElem.eq
  have hUF : (U.val * F)ᴴ * (U.val * F) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val, hu,
      Matrix.one_mul, hFi]
  have hFW : (F * W.val)ᴴ * (F * W.val) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F, hFi, Matrix.one_mul, hw]
  have hpair : (F * W.val)ᴴ * (U.val * F) = matrixRectAbs A := by
    rw [conjTranspose_mul, hW.eq, Matrix.mul_assoc]
    exact hWA
  have hgram : Aᴴ * A = (U.val * F)ᴴ * P * (U.val * F) := by
    simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, ← hFf, Matrix.mul_assoc]
  have hle : Aᴴ * A ≤ 1 := by
    rw [hgram, ← matrixProjection_compression_gram hP]
    exact (matrixProjection_compression_gram_le hP _).trans_eq hUF
  have htrace := matrixTraceReal_mono r (matrixRectAbs_ge_gram_of_gram_le_one hle)
  have htr : matrixTraceReal r (1 : CMatrix n) = matrixTraceReal r P := by
    rw [← hFi, matrixTraceReal_mul_comm, hFf]
  have hUP : (U.val * P)ᴴ * (U.val * P) = P := by
    rw [conjTranspose_mul, hp, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val,
      hu, Matrix.one_mul, hi]
  have hPU : matrixTraceReal r ((P * U.val)ᴴ * (P * U.val)) = matrixTraceReal r P := by
    rw [matrixProjection_compression_gram hP, matrixTraceReal_mul_comm r (U.valᴴ * P) U.val,
      ← Matrix.mul_assoc, hv, Matrix.one_mul]
  have hcross : matrixTraceReal r ((U.val * P)ᴴ * (P * U.val)) =
      matrixTraceReal r (Aᴴ * A) := by
    rw [hgram, conjTranspose_mul, hp, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P]
    simp only [Matrix.mul_assoc]
    rw [matrixTraceReal_mul_comm r P, matrixTraceReal_mul_comm r Fᴴ]
    simp only [Matrix.mul_assoc, hFf]
  refine ⟨W, hW, ?_⟩
  rw [rectHSNorm_sub_comm r (U.val * F), rectHSNorm_sub_comm r (P * U.val),
    rectHSNorm_sub_sq, rectHSNorm_sub_sq, hFW, hUF, hpair, hUP, hPU, hcross, htr]
  linarith only [htrace]


end Slice
