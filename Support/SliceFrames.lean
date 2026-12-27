import Support.SliceIntegral
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Projection

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixRectangularPolar.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem matrixRectAbs_isHermitian (X : Matrix ι κ ℂ) :
    Matrix.IsHermitian (matrixRectAbs X) := (matrixRectAbs_nonneg X).isSelfAdjoint

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixPolarDilation.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem matrixSqrt_eq_real_cfc {A : Matrix ι ι ℂ} (hA : 0 ≤ A) :
    CFC.sqrt A = cfc Real.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc]

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixPolarUnitary.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem matrixRectAbs_unitary_left (V : Matrix.unitaryGroup ι ℂ) (X : Matrix ι κ ℂ) :
    matrixRectAbs (V.val * X) = matrixRectAbs X := by
  have hV : V.valᴴ * V.val = 1 := V.prop.1
  unfold matrixRectAbs
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.valᴴ V.val,
    hV, Matrix.one_mul]

omit [DecidableEq ι] in
theorem matrixRectAbs_unitary_right_intertwine (U : Matrix.unitaryGroup κ ℂ) (X : Matrix ι κ ℂ) :
    matrixRectAbs X * U.val = U.val * matrixRectAbs (X * U.val) := by
  have hU : U.val * U.valᴴ = 1 := U.prop.2
  rw [matrixRectAbs, matrixRectAbs,
    matrixSqrt_eq_real_cfc (Matrix.posSemidef_conjTranspose_mul_self X).nonneg,
    matrixSqrt_eq_real_cfc (Matrix.posSemidef_conjTranspose_mul_self (X * U.val)).nonneg]
  apply matrix_cfc_intertwine (Matrix.isHermitian_conjTranspose_mul_self X)
    (Matrix.isHermitian_conjTranspose_mul_self (X * U.val)) Real.sqrt U.val
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.val U.valᴴ, hU, Matrix.one_mul]

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/RectangularNormalizedTrace.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def matrixTraceReal (r : Nat) (A : Matrix ι ι ℂ) : ℝ := A.trace.re / r

@[simp] theorem matrixTraceReal_zero (r : Nat) : matrixTraceReal r (0 : Matrix ι ι ℂ) = 0 := by
  simp [matrixTraceReal]

@[simp] theorem matrixTraceReal_add (r : Nat) (A B : Matrix ι ι ℂ) :
    matrixTraceReal r (A + B) = matrixTraceReal r A + matrixTraceReal r B := by
  simp [matrixTraceReal, add_div]

@[simp] theorem matrixTraceReal_sub (r : Nat) (A B : Matrix ι ι ℂ) :
    matrixTraceReal r (A - B) = matrixTraceReal r A - matrixTraceReal r B := by
  simp [matrixTraceReal, sub_div]

@[simp] theorem matrixTraceReal_sum {μ : Type*} (r : Nat) (s : Finset μ) (A : μ → Matrix ι ι ℂ) :
    matrixTraceReal r (∑ i ∈ s, A i) = ∑ i ∈ s, matrixTraceReal r (A i) := by
  simp [matrixTraceReal, Finset.sum_div]

@[simp] theorem matrixTraceReal_real_smul (r : Nat) (c : ℝ) (A : Matrix ι ι ℂ) :
    matrixTraceReal r (c • A) = c * matrixTraceReal r A := by
  simp [matrixTraceReal, mul_div_assoc]

theorem matrixTraceReal_mul_comm (r : Nat) (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    matrixTraceReal r (A * B) = matrixTraceReal r (B * A) := by
  simp only [matrixTraceReal, Matrix.trace_mul_comm A B]

theorem matrixTraceReal_gram (r : Nat) (X : Matrix ι κ ℂ) :
    matrixTraceReal r (Xᴴ * X) = rectHSNorm r X ^ 2 := by
  rw [matrixTraceReal, rectangular_trace_gram, Complex.ofReal_re, rectHSNorm_sq]

theorem matrixTraceReal_nonneg [DecidableEq ι] (r : Nat) {A : Matrix ι ι ℂ} (hA : 0 ≤ A) :
    0 ≤ matrixTraceReal r A := by
  apply div_nonneg _ (Nat.cast_nonneg r)
  exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp hA).trace_nonneg).1

theorem matrixTraceReal_mono [DecidableEq ι] (r : Nat) {A B : Matrix ι ι ℂ} (hAB : A ≤ B) :
    matrixTraceReal r A ≤ matrixTraceReal r B := by
  have he := matrixTraceReal_nonneg r (sub_nonneg.mpr hAB)
  rw [matrixTraceReal_sub] at he
  linarith

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixProjectionSubrank.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrixProjection_eigenvalues_mem {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (i : ι) :
    hP.isSelfAdjoint.isHermitian.eigenvalues i = 0 ∨ hP.isSelfAdjoint.isHermitian.eigenvalues i = 1 := by
  have he := hP.isIdempotentElem.spectrum_subset ℝ
    (hP.isSelfAdjoint.isHermitian.eigenvalues_mem_spectrum_real i)
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he

theorem matrixTraceReal_projection_rank (r : Nat) {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixTraceReal r P = (P.rank : ℝ) / r := by
  classical
  rw [matrixTraceReal, hP.isSelfAdjoint.isHermitian.trace_eq_sum_eigenvalues,
    hP.isSelfAdjoint.isHermitian.rank_eq_card_non_zero_eigs]
  simp only [Complex.re_sum, Fintype.card_subtype, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases matrixProjection_eigenvalues_mem hP i with hi | hi <;> simp [hi]

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixProjectionFrames.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Orthonormal matrix frames for actual projection ranges

The nonzero eigenvectors of a projection form a rectangular matrix
with initial identity and final projection equal to the given matrix.
-/

namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixProjectionFrame {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    Matrix ι {i // hP.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0} ℂ :=
  hP.isSelfAdjoint.isHermitian.eigenvectorUnitary.val.submatrix id Subtype.val

theorem matrixProjectionFrame_initial {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    (matrixProjectionFrame hP)ᴴ * matrixProjectionFrame hP = 1 := by
  have hU : hP.isSelfAdjoint.isHermitian.eigenvectorUnitary.valᴴ *
      hP.isSelfAdjoint.isHermitian.eigenvectorUnitary.val = 1 :=
    hP.isSelfAdjoint.isHermitian.eigenvectorUnitary.prop.1
  rw [matrixProjectionFrame, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ Subtype.val id Subtype.val Function.bijective_id,
    hU,
    Matrix.submatrix_one _ Subtype.val_injective]

theorem matrixProjectionFrame_final {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixProjectionFrame hP * (matrixProjectionFrame hP)ᴴ = P := by
  classical
  let H := hP.isSelfAdjoint.isHermitian
  conv_rhs => rw [H.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext i j
  change (∑ k : {i // H.eigenvalues i ≠ 0}, H.eigenvectorUnitary.val i k.val *
    star (H.eigenvectorUnitary.val j k.val)) =
    ∑ k, (H.eigenvectorUnitary.val * Matrix.diagonal (fun k => (H.eigenvalues k : ℂ))) i k *
      star (H.eigenvectorUnitary.val j k)
  simp only [Matrix.mul_diagonal]
  have he (k : ι) : H.eigenvectorUnitary.val i k * (↑(H.eigenvalues k) : ℂ) *
      star (H.eigenvectorUnitary.val j k) =
      if H.eigenvalues k ≠ 0 then H.eigenvectorUnitary.val i k * star (H.eigenvectorUnitary.val j k) else 0 := by
    rcases matrixProjection_eigenvalues_mem hP k with hk | hk <;> simp [hk]
  change (∑ k : {i // H.eigenvalues i ≠ 0}, H.eigenvectorUnitary.val i k.val *
    star (H.eigenvectorUnitary.val j k.val)) =
    ∑ k, H.eigenvectorUnitary.val i k * (↑(H.eigenvalues k) : ℂ) * star (H.eigenvectorUnitary.val j k)
  simp_rw [he]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun k => H.eigenvalues k ≠ 0))
    (by simp) (fun k => H.eigenvectorUnitary.val i k * star (H.eigenvectorUnitary.val j k))).symm

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixProjectionIsometry.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


namespace MIPStar.Connes.AltPort

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem exists_matrixPartialIsometry_of_rank_eq {P : Matrix κ κ ℂ} {Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hrank : P.rank = Q.rank) :
    ∃ W : Matrix ι κ ℂ, Wᴴ * W = P ∧ W * Wᴴ = Q := by
  classical
  let α := {i // hP.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0}
  let β := {i // hQ.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0}
  have hcard : Fintype.card α = Fintype.card β := by
    rw [← hP.isSelfAdjoint.isHermitian.rank_eq_card_non_zero_eigs,
      ← hQ.isSelfAdjoint.isHermitian.rank_eq_card_non_zero_eigs]
    exact hrank
  let e : α ≃ β := Fintype.equivOfCardEq hcard
  let F := matrixProjectionFrame hP
  let G := (matrixProjectionFrame hQ).submatrix id e
  have hFi : Fᴴ * F = 1 := matrixProjectionFrame_initial hP
  have hFf : F * Fᴴ = P := matrixProjectionFrame_final hP
  have hGi : Gᴴ * G = 1 := by
    dsimp only [G]
    rw [Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ e id e Function.bijective_id,
      matrixProjectionFrame_initial hQ, Matrix.submatrix_one_equiv]
  have hGf : G * Gᴴ = Q := by
    dsimp only [G]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      matrixProjectionFrame_final hQ, Matrix.submatrix_id_id]
  refine ⟨G * Fᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      (F * Gᴴ) * (G * Fᴴ) = F * (Gᴴ * G) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hGi, Matrix.mul_one, hFf]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      (G * Fᴴ) * (F * Gᴴ) = G * (Fᴴ * F) * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hFi, Matrix.mul_one, hGf]

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixCornerUnitary.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem rectHSNorm_frame_mul (r : Nat) {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1)
    (X : Matrix κ ν ℂ) : rectHSNorm r (F * X) = rectHSNorm r X := by
  have he : (F * X)ᴴ * (F * X) = Xᴴ * X := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F X,
      hF, Matrix.one_mul]
  rw [rectHSNorm_eq_sqrt_gram, he, ← rectHSNorm_eq_sqrt_gram]

omit [DecidableEq ι] in
theorem rectHSNorm_mul_frame_adjoint (r : Nat) {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1)
    (X : Matrix ν κ ℂ) : rectHSNorm r (X * Fᴴ) = rectHSNorm r X := by
  rw [← rectHSNorm_conjTranspose r (X * Fᴴ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, rectHSNorm_frame_mul r hF, rectHSNorm_conjTranspose]

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixPolarCompletionDistance.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem matrixTraceReal_conjTranspose (r : Nat) (A : Matrix ι ι ℂ) :
    matrixTraceReal r Aᴴ = matrixTraceReal r A := by
  simp [matrixTraceReal, Matrix.trace_conjTranspose]

omit [DecidableEq ι] [DecidableEq κ] in
theorem rectHSNorm_sub_sq (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (X - Y) ^ 2 = matrixTraceReal r (Xᴴ * X) + matrixTraceReal r (Yᴴ * Y) -
      2 * matrixTraceReal r (Xᴴ * Y) := by
  have hcross : matrixTraceReal r (Yᴴ * X) = matrixTraceReal r (Xᴴ * Y) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      matrixTraceReal_conjTranspose r (Xᴴ * Y)
  have he := matrixTraceReal_gram r (X - Y)
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, matrixTraceReal_sub, hcross] at he
  linarith

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem matrixProjection_compression_gram {E : Matrix ι ι ℂ}
    (hE : IsStarProjection E) (Y : Matrix ι κ ℂ) :
    (E * Y)ᴴ * (E * Y) = Yᴴ * E * Y := by
  rw [Matrix.conjTranspose_mul, hE.isSelfAdjoint.isHermitian.eq]
  calc
    _ = Yᴴ * (E * E) * Y := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hE.isIdempotentElem.eq]

omit [DecidableEq κ] in
theorem matrixProjection_compression_gram_le {E : Matrix ι ι ℂ}
    (hE : IsStarProjection E) (Y : Matrix ι κ ℂ) :
    (E * Y)ᴴ * (E * Y) ≤ Yᴴ * Y := by
  have he := (Matrix.nonneg_iff_posSemidef.mp hE.one_sub.nonneg).conjTranspose_mul_mul_same Y
  rw [matrixProjection_compression_gram hE]
  apply sub_nonneg.mp
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using he.nonneg

theorem le_sqrt_self_of_le_one {x : ℝ} (hx : x ≤ 1) : x ≤ Real.sqrt x := by
  rcases le_total x 0 with h | h
  · exact h.trans (Real.sqrt_nonneg x)
  exact Real.le_sqrt_of_sq_le (by nlinarith)

omit [DecidableEq ι] in
theorem matrixRectAbs_ge_gram_of_gram_le_one {X : Matrix ι κ ℂ} (hX : Xᴴ * X ≤ 1) :
    Xᴴ * X ≤ matrixRectAbs X := by
  have hA := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hid : cfc (fun x : ℝ => x) (Xᴴ * X) = Xᴴ * X := cfc_id' ℝ _ hA.isSelfAdjoint
  rw [matrixRectAbs, matrixSqrt_eq_real_cfc hA]
  conv_lhs => rw [← hid]
  apply cfc_mono _ ((Xᴴ * X).finite_real_spectrum.continuousOn _) ((Xᴴ * X).finite_real_spectrum.continuousOn _)
  intro x hx
  exact le_sqrt_self_of_le_one ((CFC.le_one_iff (R := ℝ) _ hA.isSelfAdjoint).mp hX x hx)

end MIPStar.Connes.AltPort
