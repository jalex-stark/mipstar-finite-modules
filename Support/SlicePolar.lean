import Support.SliceFrames
import Mathlib.Tactic.Abel

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixSupportInverse.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Spectral supports and generalized inverses

These are actual functions of a finite Hermitian matrix. The reciprocal
is zero on the kernel; its continuity is needed only on the finite spectrum.
-/

namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixRealSupport (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => if t = 0 then 0 else 1) A

noncomputable def matrixRealInv (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => t⁻¹) A

theorem matrixRealSupport_isStarProjection (A : Matrix ι ι ℂ) :
    IsStarProjection (matrixRealSupport A) := by
  constructor
  · show matrixRealSupport A * matrixRealSupport A = matrixRealSupport A
    rw [matrixRealSupport, ← cfc_mul _ _ A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    apply cfc_congr
    intro t _
    dsimp only
    split_ifs <;> simp
  · exact IsSelfAdjoint.cfc

theorem matrixRealInv_isSelfAdjoint (A : Matrix ι ι ℂ) :
    IsSelfAdjoint (matrixRealInv A) := IsSelfAdjoint.cfc

theorem matrixRealSupport_mul {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    matrixRealSupport A * A = A := by
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id ℝ A
  conv_lhs => rhs; rw [← hid]
  rw [matrixRealSupport, ← cfc_mul _ _ A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  calc
    _ = cfc (fun t : ℝ => t) A := by
      apply cfc_congr
      intro t _
      dsimp only
      split_ifs with ht <;> simp_all
    _ = A := hid

theorem mul_matrixRealSupport {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    A * matrixRealSupport A = A := by
  have he := congrArg star (matrixRealSupport_mul hA)
  simpa only [StarMul.star_mul, hA.isSelfAdjoint.star_eq,
    (matrixRealSupport_isStarProjection A).isSelfAdjoint.star_eq] using he

theorem matrixRealInv_mul {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    matrixRealInv A * A = matrixRealSupport A := by
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id ℝ A
  conv_lhs => rhs; rw [← hid]
  rw [matrixRealInv, matrixRealSupport, ← cfc_mul _ _ A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro t _
  dsimp only
  split_ifs with ht <;> simp_all

theorem mul_matrixRealInv {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    A * matrixRealInv A = matrixRealSupport A := by
  have he := congrArg star (matrixRealInv_mul hA)
  simpa only [StarMul.star_mul, hA.isSelfAdjoint.star_eq, (matrixRealInv_isSelfAdjoint A).star_eq,
    (matrixRealSupport_isStarProjection A).isSelfAdjoint.star_eq] using he

theorem matrixRealSupport_mul_inv (A : Matrix ι ι ℂ) :
    matrixRealSupport A * matrixRealInv A = matrixRealInv A := by
  rw [matrixRealSupport, matrixRealInv, ← cfc_mul _ _ A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro t _
  dsimp only
  split_ifs with ht <;> simp_all

theorem matrixRealInv_mul_support (A : Matrix ι ι ℂ) :
    matrixRealInv A * matrixRealSupport A = matrixRealInv A := by
  have he := congrArg star (matrixRealSupport_mul_inv A)
  simpa only [StarMul.star_mul, (matrixRealInv_isSelfAdjoint A).star_eq,
    (matrixRealSupport_isStarProjection A).isSelfAdjoint.star_eq] using he

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixRectangularPolar.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Actual rectangular polar decomposition

The polar factor is X times the spectral generalized inverse of |X|.
Its initial projection is the support of |X| and its final Gram matrix
is a projection. All statements allow a nontrivial kernel.
-/

namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

noncomputable def matrixRectPolar (X : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  X * matrixRealInv (matrixRectAbs X)

theorem matrix_mul_absSupport (X : Matrix ι κ ℂ) :
    X * matrixRealSupport (matrixRectAbs X) = X := by
  let P := matrixRealSupport (matrixRectAbs X)
  have hP : IsStarProjection P := matrixRealSupport_isStarProjection (matrixRectAbs X)
  have hPA : (1 - P) * matrixRectAbs X = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, matrixRealSupport_mul (matrixRectAbs_isHermitian X), sub_self]
  have hz : X * (1 - P) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, hP.one_sub.isSelfAdjoint.isHermitian.eq]
    calc
      _ = (1 - P) * (Xᴴ * X) * (1 - P) := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * (matrixRectAbs X * matrixRectAbs X) * (1 - P) := by
        rw [matrixRectAbs_mul_self]
      _ = 0 := by rw [← Matrix.mul_assoc (1 - P), hPA, Matrix.zero_mul, Matrix.zero_mul]
  have he : X - X * P = 0 := by simpa only [Matrix.mul_sub, Matrix.mul_one] using hz
  exact (sub_eq_zero.mp he).symm

theorem matrixRectPolar_mul_abs (X : Matrix ι κ ℂ) :
    matrixRectPolar X * matrixRectAbs X = X := by
  rw [matrixRectPolar, Matrix.mul_assoc,
    matrixRealInv_mul (matrixRectAbs_isHermitian X), matrix_mul_absSupport]

theorem matrixRectPolar_initial (X : Matrix ι κ ℂ) :
    (matrixRectPolar X)ᴴ * matrixRectPolar X = matrixRealSupport (matrixRectAbs X) := by
  rw [matrixRectPolar, Matrix.conjTranspose_mul,
    (matrixRealInv_isSelfAdjoint (matrixRectAbs X)).isHermitian.eq]
  calc
    _ = matrixRealInv (matrixRectAbs X) * (Xᴴ * X) * matrixRealInv (matrixRectAbs X) := by
      simp only [Matrix.mul_assoc]
    _ = matrixRealInv (matrixRectAbs X) * (matrixRectAbs X * matrixRectAbs X) *
        matrixRealInv (matrixRectAbs X) := by rw [matrixRectAbs_mul_self]
    _ = matrixRealSupport (matrixRectAbs X) := by
      rw [← Matrix.mul_assoc _ (matrixRectAbs X), matrixRealInv_mul (matrixRectAbs_isHermitian X),
        matrixRealSupport_mul (matrixRectAbs_isHermitian X),
        mul_matrixRealInv (matrixRectAbs_isHermitian X)]

theorem matrixRectPolar_mul_support (X : Matrix ι κ ℂ) :
    matrixRectPolar X * matrixRealSupport (matrixRectAbs X) = matrixRectPolar X := by
  rw [matrixRectPolar, Matrix.mul_assoc, matrixRealInv_mul_support]

theorem matrixRectPolar_partial_isometry (X : Matrix ι κ ℂ) :
    matrixRectPolar X * (matrixRectPolar X)ᴴ * matrixRectPolar X = matrixRectPolar X := by
  rw [Matrix.mul_assoc, matrixRectPolar_initial, matrixRectPolar_mul_support]

theorem matrixRectPolar_initial_projection (X : Matrix ι κ ℂ) :
    IsStarProjection ((matrixRectPolar X)ᴴ * matrixRectPolar X) := by
  rw [matrixRectPolar_initial]
  exact matrixRealSupport_isStarProjection _

theorem matrixRectPolar_final_projection (X : Matrix ι κ ℂ) :
    IsStarProjection (matrixRectPolar X * (matrixRectPolar X)ᴴ) := by
  constructor
  · change (matrixRectPolar X * (matrixRectPolar X)ᴴ) *
      (matrixRectPolar X * (matrixRectPolar X)ᴴ) = _
    rw [← Matrix.mul_assoc, matrixRectPolar_partial_isometry]
  · show (matrixRectPolar X * (matrixRectPolar X)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem matrixRectPolar_final_mul (X : Matrix ι κ ℂ) :
    (matrixRectPolar X * (matrixRectPolar X)ᴴ) * X = X := by
  calc
    _ = (matrixRectPolar X * (matrixRectPolar X)ᴴ) *
        (matrixRectPolar X * matrixRectAbs X) := by rw [matrixRectPolar_mul_abs]
    _ = X := by rw [← Matrix.mul_assoc, matrixRectPolar_partial_isometry, matrixRectPolar_mul_abs]

end MIPStar.Connes.AltPort

/-!
# Unitary polar completion without enlarging the matrix space

We specialize the construction from Gao–Yu–Zhi, ThomGame/Analysis/
MatrixPolarCompletion.lean (714041680d5a7125d0f475d63241e433fce65713)
to square matrices. The bound for the full Gram defect uses positivity
of the absolute value and does not require a contraction.
-/
namespace Slice

open MIPStar.Connes.AltPort Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ}

private theorem partial_right {W : CMatrix d} (hp : IsStarProjection (Wᴴ * W)) :
    W * (Wᴴ * W) = W := by
  let P := Wᴴ * W
  have h : W * (1 - P) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᴴ W (1 - P)]
    change _ * (P * (1 - P)) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hp.isIdempotentElem.eq, sub_self, Matrix.mul_zero]
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  exact (sub_eq_zero.mp h).symm

theorem complete (X : CMatrix d) :
    ∃ U : UnitaryMatrix d, U.valᴴ * X = matrixRectAbs X := by
  let V := matrixRectPolar X
  let I := Vᴴ * V
  let F := V * Vᴴ
  have hI : IsStarProjection I := matrixRectPolar_initial_projection X
  have hF : IsStarProjection F := matrixRectPolar_final_projection X
  have hr : (1 - I).rank = (1 - F).rank := by
    have e := matrixTraceReal_mul_comm 1 Vᴴ V
    change matrixTraceReal 1 I = matrixTraceReal 1 F at e
    have h : matrixTraceReal 1 (1 - I) = matrixTraceReal 1 (1 - F) := by
      rw [matrixTraceReal_sub, matrixTraceReal_sub, e]
    rw [matrixTraceReal_projection_rank _ hI.one_sub,
      matrixTraceReal_projection_rank _ hF.one_sub, Nat.cast_one, div_one, div_one] at h
    exact_mod_cast h
  obtain ⟨W, hWi, hWf⟩ := exists_matrixPartialIsometry_of_rank_eq hI.one_sub hF.one_sub hr
  have hW : IsStarProjection (Wᴴ * W) := hWi.symm ▸ hI.one_sub
  have hWright : W * (1 - I) = W := by rw [← hWi]; exact partial_right hW
  have hWleft : (1 - F) * W = W := by rw [← hWf, Matrix.mul_assoc, hWi, hWright]
  have hVright : V * I = V := partial_right hI
  have hVleft : F * V = V := matrixRectPolar_partial_isometry X
  have hVWi : V * Wᴴ = 0 := by
    have he : (1 - I) * Wᴴ = Wᴴ := by
      simpa only [conjTranspose_mul, hI.one_sub.isSelfAdjoint.isHermitian.eq] using
        congrArg Matrix.conjTranspose hWright
    rw [← he, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hVright,
      sub_self, Matrix.zero_mul]
  have hVWf : Vᴴ * W = 0 := by
    have hf : Vᴴ * F = Vᴴ := by
      simpa only [conjTranspose_mul, hF.isSelfAdjoint.isHermitian.eq] using
        congrArg Matrix.conjTranspose hVleft
    rw [← hWleft, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hf,
      sub_self, Matrix.zero_mul]
  have hWVi : W * Vᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hVWi
  have hWVf : Wᴴ * V = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hVWf
  have h1 : (V + W)ᴴ * (V + W) = 1 := by
    simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hVWf, hWVf, hWi]
    change I + 0 + (0 + (1 - I)) = 1
    abel
  have h2 : (V + W) * (V + W)ᴴ = 1 := by
    simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hVWi, hWVi, hWf]
    change F + 0 + (0 + (1 - F)) = 1
    abel
  refine ⟨⟨V + W, h1, h2⟩, ?_⟩
  change (V + W)ᴴ * X = _
  have hx : V * matrixRectAbs X = X := matrixRectPolar_mul_abs X
  calc
    _ = (V + W)ᴴ * (V * matrixRectAbs X) := by rw [hx]
    _ = matrixRectAbs X := by
      rw [← Matrix.mul_assoc, conjTranspose_add, Matrix.add_mul, hWVf, add_zero]
      change (matrixRectPolar X)ᴴ * matrixRectPolar X * matrixRectAbs X = _
      rw [matrixRectPolar_initial, matrixRealSupport_mul (matrixRectAbs_isHermitian X)]


/-- The factor (I+B) expands Hilbert-Schmidt norm whenever B is positive. -/
theorem expand_pos {B : CMatrix d} (hB : 0 ≤ B) (Y : CMatrix d) :
    rectHSNorm d Y ≤ rectHSNorm d ((1 + B) * Y) := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [← matrixTraceReal_gram, ← matrixTraceReal_gram]
  apply matrixTraceReal_mono
  have he : 0 ≤ (1 + B)ᴴ * (1 + B) - 1 := by
    have hp := (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
    rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, add_assoc, add_sub_cancel_left]
    exact add_nonneg hB (add_nonneg (by rwa [hB.isSelfAdjoint.isHermitian.eq]) hp)
  have h := ((Matrix.nonneg_iff_posSemidef.mp he).conjTranspose_mul_mul_same Y).nonneg
  apply sub_nonneg.mp
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.conjTranspose_mul] using h

theorem polar (d : ℕ) (A : CMatrix d) :
    ∃ U : UnitaryMatrix d, rectHSNorm d (U.val - A) ≤ rectHSNorm d (Aᴴ * A - 1) := by
  obtain ⟨U, hu⟩ := complete A
  refine ⟨U, ?_⟩
  have hi : U.valᴴ * U.val = 1 := U.prop.1
  rw [← rectHSNorm_unitary_mul d U⁻¹]
  change rectHSNorm d (U.valᴴ * (U.val - A)) ≤ _
  rw [Matrix.mul_sub, hi, hu, rectHSNorm_sub_comm]
  refine (expand_pos (matrixRectAbs_nonneg A) (matrixRectAbs A - 1)).trans_eq ?_
  congr 1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, matrixRectAbs_mul_self]
  abel

end Slice
