import Support.SliceBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.CStarAlgebra.Matrix

/- Gao–Yu–Zhi, ThomGame/Analysis/SpectralStepCoarea.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Scalar spectral cuts and finite weighted coarea

The squared difference of two upper spectral indicators is exactly
the indicator of the interval between their endpoints. These are
actual Lebesgue integrals, including the endpoint conventions.
-/

namespace MIPStar.Connes.AltPort

open MeasureTheory Set
open scoped BigOperators

noncomputable def spectralStep (s x : ℝ) : ℝ := if s ≤ x then 1 else 0

theorem spectralStep_nonneg (s x : ℝ) : 0 ≤ spectralStep s x := by
  unfold spectralStep
  split_ifs <;> norm_num

theorem spectralStep_sq (s x : ℝ) : spectralStep s x ^ 2 = spectralStep s x := by
  unfold spectralStep
  split_ifs <;> norm_num

theorem spectralStep_sq_sub (x y : ℝ) :
    (fun s => (spectralStep s y - spectralStep s x) ^ 2) =
      (Ioc (min x y) (max x y)).indicator (fun _ => (1 : ℝ)) := by
  funext s
  by_cases hx : s ≤ x <;> by_cases hy : s ≤ y <;>
    simp [spectralStep, Set.indicator, hx, hy]

theorem spectralStep_sq_sub_integrable (x y : ℝ) :
    Integrable (fun s => (spectralStep s y - spectralStep s x) ^ 2) := by
  rw [spectralStep_sq_sub]
  exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

theorem spectralStep_sq_sub_integral (x y : ℝ) :
    (∫ s, (spectralStep s y - spectralStep s x) ^ 2) = |y - x| := by
  rw [spectralStep_sq_sub, integral_indicator_const, Real.volume_real_Ioc_of_le (min_le_max),
    smul_eq_mul, mul_one]
  · exact max_sub_min_eq_abs x y
  · exact measurableSet_Ioc

theorem spectralStep_sq_sub_intervalIntegral_le (a b x y : ℝ) (hab : a ≤ b) :
    (∫ s in a..b, (spectralStep s y - spectralStep s x) ^ 2) ≤ |y - x| := by
  rw [intervalIntegral.integral_of_le hab, ← spectralStep_sq_sub_integral x y]
  exact setIntegral_le_integral (spectralStep_sq_sub_integrable x y)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

theorem exists_le_intervalIntegral_average {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) :
    ∃ s ∈ Icc a b, f s ≤ (∫ t in a..b, f t) / (b - a) := by
  obtain ⟨s, hs, hf⟩ := exists_le_setAverage
    (μ := volume) (s := Ioc a b) (by simpa using hab) (by simp [Real.volume_Ioc]) hf.1
  refine ⟨s, Ioc_subset_Icc_self hs, ?_⟩
  simpa only [setAverage_eq, Real.volume_real_Ioc_of_le hab.le,
    intervalIntegral.integral_of_le hab.le, div_eq_inv_mul, smul_eq_mul] using hf

variable {ι : Type*} [Fintype ι]

theorem weighted_abs_sum_sq_le (c z : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i * |z i|) ^ 2 ≤ (∑ i, c i) * ∑ i, c i * z i ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => hc i
  · exact fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  · intro i _
    rw [mul_pow, sq_abs]
    nlinarith

theorem weighted_spectralStep_intervalIntegrable (a b : ℝ) (c x y : ι → ℝ) :
    IntervalIntegrable (fun s => ∑ i, c i * (spectralStep s (y i) - spectralStep s (x i)) ^ 2)
      volume a b := by
  have he : (fun s => ∑ i, c i * (spectralStep s (y i) - spectralStep s (x i)) ^ 2) =
      ∑ i, (fun s => c i * (spectralStep s (y i) - spectralStep s (x i)) ^ 2) := by
    funext s
    simp only [Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum Finset.univ fun i _ =>
    ((spectralStep_sq_sub_integrable (x i) (y i)).const_mul (c i)).intervalIntegrable

theorem weighted_spectralStep_coarea (a b : ℝ) (hab : a ≤ b) (c x y : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    (∫ s in a..b, ∑ i, c i * (spectralStep s (y i) - spectralStep s (x i)) ^ 2) ≤
      Real.sqrt ((∑ i, c i) * ∑ i, c i * (y i - x i) ^ 2) := by
  calc
    _ = ∑ i, c i * ∫ s in a..b, (spectralStep s (y i) - spectralStep s (x i)) ^ 2 := by
      rw [intervalIntegral.integral_finset_sum]
      · simp only [intervalIntegral.integral_const_mul]
      · intro i _
        exact ((spectralStep_sq_sub_integrable (x i) (y i)).const_mul (c i)).intervalIntegrable
    _ ≤ ∑ i, c i * |y i - x i| := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (spectralStep_sq_sub_intervalIntegral_le a b _ _ hab) (hc i)
    _ ≤ _ := Real.le_sqrt_of_sq_le (weighted_abs_sum_sq_le c (fun i => y i - x i) hc)

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/SquareSpectralCoarea.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-! Coarea for squared spectral thresholds, with the two-factor Connes estimate. -/

namespace MIPStar.Connes.AltPort

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem weighted_abs_product_sum_sq_le (c x y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i * |x i| * |y i|) ^ 2 ≤
      (∑ i, c i * x i ^ 2) * (∑ i, c i * y i ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  · exact fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  · intro i _
    simp only [mul_pow, sq_abs]
    nlinarith

theorem weighted_square_difference_sum_le (c x y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i * |y i ^ 2 - x i ^ 2|) ≤
      Real.sqrt (∑ i, c i * (y i - x i) ^ 2) *
        Real.sqrt (∑ i, c i * (y i + x i) ^ 2) := by
  have he (i : ι) : |y i ^ 2 - x i ^ 2| = |y i - x i| * |y i + x i| := by
    rw [← abs_mul]
    congr 1
    ring
  simp only [he, ← mul_assoc]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _))]
  exact Real.le_sqrt_of_sq_le (weighted_abs_product_sum_sq_le c
    (fun i => y i - x i) (fun i => y i + x i) hc)

theorem weighted_squareSteps_integrable (c x y : ι → ℝ) :
    Integrable (fun s => ∑ i, c i *
      (spectralStep s (y i ^ 2) - spectralStep s (x i ^ 2)) ^ 2) := by
  apply integrable_finset_sum
  intro i _
  exact (spectralStep_sq_sub_integrable (x i ^ 2) (y i ^ 2)).const_mul (c i)

theorem weighted_squareSteps_integral (c x y : ι → ℝ) :
    (∫ s, ∑ i, c i * (spectralStep s (y i ^ 2) - spectralStep s (x i ^ 2)) ^ 2) =
      ∑ i, c i * |y i ^ 2 - x i ^ 2| := by
  rw [integral_finset_sum]
  · simp only [integral_const_mul, spectralStep_sq_sub_integral]
  · intro i _
    exact (spectralStep_sq_sub_integrable (x i ^ 2) (y i ^ 2)).const_mul (c i)

theorem weighted_squareSteps_coarea (c x y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∫ s, ∑ i, c i * (spectralStep s (y i ^ 2) - spectralStep s (x i ^ 2)) ^ 2) ≤
      Real.sqrt (∑ i, c i * (y i - x i) ^ 2) *
        Real.sqrt (∑ i, c i * (y i + x i) ^ 2) := by
  rw [weighted_squareSteps_integral]
  exact weighted_square_difference_sum_le c x y hc

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixSpectralCut.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Actual matrix spectral projections (energy-independent part)

Upper spectral cuts use the matrix continuous functional calculus.
Every scalar function is continuous on the finite spectrum, so no
global continuity of the indicator is assumed.
-/

namespace MIPStar.Connes.AltPort

open scoped BigOperators Matrix.Norms.L2Operator

variable {d h : Nat} {X : CMatrix d}

noncomputable def matrixSpectralCut (X : CMatrix d) (s : ℝ) : CMatrix d :=
  cfc (spectralStep s) X

noncomputable def matrixEigenbasisTuple (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) : Fin h → UnitaryMatrix d :=
  fun r => hX.eigenvectorUnitary⁻¹ * U r * hX.eigenvectorUnitary

theorem matrix_cfc_conjugate (hX : Matrix.IsHermitian X) (f : ℝ → ℝ) :
    cfc f X = matrixUnitaryConjugation hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ))) := by
  rw [hX.cfc_eq]
  rfl

theorem matrixSpectralCut_eq_conjugate (hX : Matrix.IsHermitian X) (s : ℝ) :
    matrixSpectralCut X s = matrixUnitaryConjugation hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => (spectralStep s (hX.eigenvalues i) : ℂ))) :=
  matrix_cfc_conjugate hX _

theorem matrix_diagonal_spectralStep_projection (e : Fin d → ℝ) (s : ℝ) :
    IsStarProjection (Matrix.diagonal (fun i => (spectralStep s (e i) : ℂ))) := by
  rw [isStarProjection_iff']
  constructor
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [← pow_two, ← Complex.ofReal_pow, spectralStep_sq]
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp

/-- Star automorphisms carry projections to projections. -/
theorem mapStarProjection {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {P : A} (hP : IsStarProjection P) (φ : A ≃⋆ₐ[ℂ] A) : IsStarProjection (φ P) := by
  rw [isStarProjection_iff'] at hP ⊢
  rw [← map_mul, hP.1, ← map_star, hP.2]
  exact ⟨rfl, rfl⟩

theorem matrixSpectralCut_isStarProjection (hX : Matrix.IsHermitian X) (s : ℝ) :
    IsStarProjection (matrixSpectralCut X s) := by
  rw [matrixSpectralCut_eq_conjugate hX]
  exact mapStarProjection (matrix_diagonal_spectralStep_projection hX.eigenvalues s)
    (Unitary.conjStarAlgAut ℂ (CMatrix d) hX.eigenvectorUnitary)

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixIntertwinerSpectral.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Spectral expansion of rectangular matrix intertwiners

The row and column spaces have independent spectral bases. The
normalization remains the explicit original dimension throughout.
-/

namespace MIPStar.Connes.AltPort

open Matrix
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def matrixIntertwinerBasis (U : Matrix.unitaryGroup ι ℂ)
    (V : Matrix.unitaryGroup κ ℂ) (X : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  U⁻¹.val * X * V.val

theorem rectHSNorm_intertwiner_basis (r : Nat) (U : Matrix.unitaryGroup ι ℂ)
    (V : Matrix.unitaryGroup κ ℂ) (X : Matrix ι κ ℂ) :
    rectHSNorm r (matrixIntertwinerBasis U V X) = rectHSNorm r X :=
  rectHSNorm_two_unitaries r U⁻¹ V X

theorem matrixIntertwinerBasis_conjugate (U : Matrix.unitaryGroup ι ℂ)
    (V : Matrix.unitaryGroup κ ℂ) (D : Matrix ι ι ℂ) (E : Matrix κ κ ℂ)
    (X : Matrix ι κ ℂ) :
    matrixIntertwinerBasis U V
      ((U.val * D * U⁻¹.val) * X - X * (V.val * E * V⁻¹.val)) =
      D * matrixIntertwinerBasis U V X - matrixIntertwinerBasis U V X * E := by
  have hU : U⁻¹.val * U.val = 1 := U.prop.1
  have hV : V⁻¹.val * V.val = 1 := V.prop.1
  simp only [matrixIntertwinerBasis, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U⁻¹.val U.val, hU, Matrix.one_mul, hV, Matrix.mul_one]

theorem rectHSNorm_diagonal_intertwiner_sq (r : Nat) (a : ι → ℝ) (b : κ → ℝ)
    (X : Matrix ι κ ℂ) :
    rectHSNorm r (Matrix.diagonal (fun i => (a i : ℂ)) * X -
      X * Matrix.diagonal (fun j => (b j : ℂ))) ^ 2 =
      (∑ i, ∑ j, ‖X i j‖ ^ 2 * (a i - b j) ^ 2) / r := by
  rw [rectHSNorm_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm (X i j), ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

theorem matrixIntertwinerBasis_cfc {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (f g : ℝ → ℝ) (X : Matrix ι κ ℂ) :
    matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary
      (cfc f A * X - X * cfc g B) =
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
        matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X -
      matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X *
        Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
  rw [hA.cfc_eq f, hB.cfc_eq g]
  exact matrixIntertwinerBasis_conjugate _ _ _ _ X

theorem rectHSNorm_cfc_intertwiner_sq (r : Nat)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (f g : ℝ → ℝ) (X : Matrix ι κ ℂ) :
    rectHSNorm r (cfc f A * X - X * cfc g B) ^ 2 =
      (∑ i, ∑ j,
        ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖ ^ 2 *
        (f (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2) / r := by
  rw [← rectHSNorm_intertwiner_basis r hA.eigenvectorUnitary hB.eigenvectorUnitary,
    matrixIntertwinerBasis_cfc hA hB, rectHSNorm_diagonal_intertwiner_sq]

theorem rectHSNorm_intertwiner_spectral_sq (r : Nat)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (X : Matrix ι κ ℂ) :
    rectHSNorm r (A * X - X * B) ^ 2 =
      (∑ i, ∑ j,
        ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖ ^ 2 *
        (hA.eigenvalues i - hB.eigenvalues j) ^ 2) / r := by
  have heA : cfc (fun t : ℝ => t) A = A := cfc_id ℝ A
  have heB : cfc (fun t : ℝ => t) B = B := cfc_id ℝ B
  simpa only [heA, heB] using
    rectHSNorm_cfc_intertwiner_sq r hA hB (fun t => t) (fun t => t) X

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixSquareSpectralCoarea.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-! Connes' joint-distribution estimate for actual finite matrix spectral projections. -/

namespace MIPStar.Connes.AltPort

open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable def matrixSquareSpectralCut {d : Nat} (A : CMatrix d) (s : ℝ) : CMatrix d :=
  cfc (fun t : ℝ => spectralStep s (t ^ 2)) A

theorem matrixSquareSpectralCut_eq_sqrt_cut {d : Nat} {A : CMatrix d}
    (hA : 0 ≤ A) (s : ℝ) : matrixSquareSpectralCut A s = matrixSpectralCut A (Real.sqrt s) := by
  unfold matrixSquareSpectralCut matrixSpectralCut
  apply cfc_congr
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA hx
  simp only [spectralStep, Real.sqrt_le_iff, hx0, true_and]

theorem matrixSquareSpectralCut_isStarProjection {d : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (s : ℝ) : IsStarProjection (matrixSquareSpectralCut A s) := by
  rw [matrixSquareSpectralCut, matrix_cfc_conjugate hA]
  exact mapStarProjection (matrix_diagonal_spectralStep_projection (fun i => hA.eigenvalues i ^ 2) s)
    (Unitary.conjStarAlgAut ℂ (CMatrix d) hA.eigenvectorUnitary)

theorem matrixSquareSpectralCut_intertwiner_sq {d e : Nat} {A : CMatrix d} {B : CMatrix e}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (X : Matrix (Fin d) (Fin e) ℂ) (s : ℝ) :
    rectHSNorm 1 (matrixSquareSpectralCut A s * X - X * matrixSquareSpectralCut B s) ^ 2 =
      ∑ i, ∑ j, ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖ ^ 2 *
        (spectralStep s (hA.eigenvalues i ^ 2) - spectralStep s (hB.eigenvalues j ^ 2)) ^ 2 := by
  simp only [matrixSquareSpectralCut, rectHSNorm_cfc_intertwiner_sq 1 hA hB, Nat.cast_one, div_one]

theorem matrixIntertwiner_plus_spectral_sq {d e : Nat} {A : CMatrix d} {B : CMatrix e}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (X : Matrix (Fin d) (Fin e) ℂ) :
    rectHSNorm 1 (A * X + X * B) ^ 2 =
      ∑ i, ∑ j, ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖ ^ 2 *
        (hA.eigenvalues i + hB.eigenvalues j) ^ 2 := by
  have he := rectHSNorm_cfc_intertwiner_sq 1 hA hB (fun t => t) (fun t => -t) X
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id ℝ A
  simpa only [hid, cfc_neg_id B hB.isSelfAdjoint, Matrix.mul_neg, sub_neg_eq_add,
    Nat.cast_one, div_one] using he

theorem matrixSquareSpectralCut_intertwiner_integrable {d e : Nat} {A : CMatrix d} {B : CMatrix e}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (X : Matrix (Fin d) (Fin e) ℂ) :
    Integrable (fun s => rectHSNorm 1
      (matrixSquareSpectralCut A s * X - X * matrixSquareSpectralCut B s) ^ 2) := by
  have he : (fun s => rectHSNorm 1
      (matrixSquareSpectralCut A s * X - X * matrixSquareSpectralCut B s) ^ 2) =
      (fun s => ∑ p : Fin d × Fin e,
        ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X p.1 p.2‖ ^ 2 *
          (spectralStep s (hA.eigenvalues p.1 ^ 2) - spectralStep s (hB.eigenvalues p.2 ^ 2)) ^ 2) := by
    funext s
    rw [matrixSquareSpectralCut_intertwiner_sq hA hB, Fintype.sum_prod_type]
  rw [he]
  exact weighted_squareSteps_integrable _ _ _

theorem matrixSquareSpectralCut_intertwiner_coarea {d e : Nat} {A : CMatrix d} {B : CMatrix e}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (X : Matrix (Fin d) (Fin e) ℂ) :
    (∫ s, rectHSNorm 1 (matrixSquareSpectralCut A s * X - X * matrixSquareSpectralCut B s) ^ 2) ≤
      rectHSNorm 1 (A * X - X * B) * rectHSNorm 1 (A * X + X * B) := by
  have h := weighted_squareSteps_coarea
    (fun p : Fin d × Fin e =>
      ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X p.1 p.2‖ ^ 2)
    (fun p => hB.eigenvalues p.2) (fun p => hA.eigenvalues p.1) (fun _ => sq_nonneg _)
  simp only [Fintype.sum_prod_type, ← matrixSquareSpectralCut_intertwiner_sq hA hB,
    ← matrixIntertwiner_plus_spectral_sq hA hB] at h
  have hm := rectHSNorm_intertwiner_spectral_sq 1 hA hB X
  simp only [Nat.cast_one, div_one] at hm
  rw [← hm, Real.sqrt_sq (rectHSNorm_nonneg _ _), Real.sqrt_sq (rectHSNorm_nonneg _ _)] at h
  exact h

theorem matrixSquareSpectralCut_unitary_coarea {d : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (U : UnitaryMatrix d) :
    (∫ s, rectHSNorm 1 (matrixSquareSpectralCut A s * U.val -
      U.val * matrixSquareSpectralCut A s) ^ 2) ≤
      2 * rectHSNorm 1 A * rectHSNorm 1 (A * U.val - U.val * A) := by
  have h := matrixSquareSpectralCut_intertwiner_coarea hA hA U.val
  have hp := rectHSNorm_add_le 1 (A * U.val) (U.val * A)
  rw [rectHSNorm_mul_unitary, rectHSNorm_unitary_mul] at hp
  have hb := mul_le_mul_of_nonneg_left hp (rectHSNorm_nonneg 1 (A * U.val - U.val * A))
  exact h.trans (by nlinarith only [hb])

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixSquareSpectralLayerCake.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-! Positive-threshold layer-cake identities for arbitrary matrix relation errors. -/

namespace MIPStar.Connes.AltPort

open MeasureTheory Set Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem spectralStep_positive_indicator (x : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun s => spectralStep s (x ^ 2)) =
      (fun s => (spectralStep s (x ^ 2) - spectralStep s 0) ^ 2) := by
  funext s
  by_cases hs : 0 < s
  · simp only [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
    rw [show spectralStep s 0 = 0 by simp [spectralStep, not_le.mpr hs], sub_zero, spectralStep_sq]
  · have h0 : s ≤ 0 := le_of_not_gt hs
    have hx : s ≤ x ^ 2 := h0.trans (sq_nonneg x)
    simp [Set.indicator, hs, spectralStep, h0, hx]

theorem spectralStep_square_integrableOn (x : ℝ) :
    IntegrableOn (fun s => spectralStep s (x ^ 2)) (Ioi (0 : ℝ)) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, spectralStep_positive_indicator]
  exact spectralStep_sq_sub_integrable 0 (x ^ 2)

theorem spectralStep_square_integral (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), spectralStep s (x ^ 2)) = x ^ 2 := by
  rw [← integral_indicator measurableSet_Ioi, spectralStep_positive_indicator,
    spectralStep_sq_sub_integral, sub_zero, abs_of_nonneg (sq_nonneg x)]

theorem rectHSNorm_right_cfc_sq {d e : Nat} {A : CMatrix d} (hA : Matrix.IsHermitian A)
    (R : Matrix (Fin e) (Fin d) ℂ) (f : ℝ → ℝ) :
    rectHSNorm 1 (R * cfc f A) ^ 2 =
      ∑ i, ∑ j, ‖(R * hA.eigenvectorUnitary.val) i j‖ ^ 2 * f (hA.eigenvalues j) ^ 2 := by
  rw [hA.cfc_eq]
  change rectHSNorm 1 (R * (hA.eigenvectorUnitary.val *
    Matrix.diagonal (fun j => (f (hA.eigenvalues j) : ℂ)) * hA.eigenvectorUnitary⁻¹.val)) ^ 2 = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rectHSNorm_mul_unitary]
  rw [rectHSNorm_sq, Nat.cast_one, div_one]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem matrixSquareSpectralCut_weighted_sq {d e : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (R : Matrix (Fin e) (Fin d) ℂ) (s : ℝ) :
    rectHSNorm 1 (R * matrixSquareSpectralCut A s) ^ 2 =
      ∑ i, ∑ j, ‖(R * hA.eigenvectorUnitary.val) i j‖ ^ 2 * spectralStep s (hA.eigenvalues j ^ 2) := by
  simp only [matrixSquareSpectralCut, rectHSNorm_right_cfc_sq hA, spectralStep_sq]

theorem matrixSquareSpectralCut_weighted_integrableOn {d e : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (R : Matrix (Fin e) (Fin d) ℂ) :
    IntegrableOn (fun s => rectHSNorm 1 (R * matrixSquareSpectralCut A s) ^ 2) (Ioi (0 : ℝ)) := by
  have he : (fun s => rectHSNorm 1 (R * matrixSquareSpectralCut A s) ^ 2) =
      (fun s => ∑ i, ∑ j, ‖(R * hA.eigenvectorUnitary.val) i j‖ ^ 2 *
        spectralStep s (hA.eigenvalues j ^ 2)) := by
    funext s
    exact matrixSquareSpectralCut_weighted_sq hA R s
  rw [he]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  exact (spectralStep_square_integrableOn (hA.eigenvalues j)).const_mul _

theorem matrixSquareSpectralCut_weighted_integral {d e : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (R : Matrix (Fin e) (Fin d) ℂ) :
    (∫ s in Ioi (0 : ℝ), rectHSNorm 1 (R * matrixSquareSpectralCut A s) ^ 2) =
      rectHSNorm 1 (R * A) ^ 2 := by
  have he : (fun s => rectHSNorm 1 (R * matrixSquareSpectralCut A s) ^ 2) =
      (fun s => ∑ i, ∑ j, ‖(R * hA.eigenvectorUnitary.val) i j‖ ^ 2 *
        spectralStep s (hA.eigenvalues j ^ 2)) := by
    funext s
    exact matrixSquareSpectralCut_weighted_sq hA R s
  rw [he, integral_finset_sum]
  · have hid : cfc (fun t : ℝ => t) A = A := cfc_id ℝ A
    have hr := rectHSNorm_right_cfc_sq hA R (fun t : ℝ => t)
    rw [hid] at hr
    rw [hr]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum]
    · simp only [integral_const_mul, spectralStep_square_integral]
    · intro j _
      exact (spectralStep_square_integrableOn (hA.eigenvalues j)).const_mul _
  · intro i _
    exact integrable_finset_sum _ (fun j _ =>
      (spectralStep_square_integrableOn (hA.eigenvalues j)).const_mul _)

theorem matrixSquareSpectralCut_mass_integral {d : Nat} {A : CMatrix d} (hA : Matrix.IsHermitian A) :
    (∫ s in Ioi (0 : ℝ), rectHSNorm 1 (matrixSquareSpectralCut A s) ^ 2) = rectHSNorm 1 A ^ 2 := by
  simpa only [Matrix.one_mul] using matrixSquareSpectralCut_weighted_integral hA (1 : CMatrix d)

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixHilbertSchmidtLipschitz.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Hilbert--Schmidt Lipschitz functional calculus

Expanding a rectangular intertwiner in the two spectral bases proves
the estimate without a commutativity assumption. Only scalar bounds
on the finite spectra are needed; the square-matrix difference bound
in ALT (2.5) is the special case with intertwiner equal to one.
-/

namespace MIPStar.Connes.AltPort

open scoped BigOperators NNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem rectHSNorm_cfc_intertwiner_sq_le (r : Nat)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (f g : ℝ → ℝ) (C : ℝ)
    (hfg : ∀ i j, (f (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2 ≤
      C * (hA.eigenvalues i - hB.eigenvalues j) ^ 2) (X : Matrix ι κ ℂ) :
    rectHSNorm r (cfc f A * X - X * cfc g B) ^ 2 ≤
      C * rectHSNorm r (A * X - X * B) ^ 2 := by
  rw [rectHSNorm_cfc_intertwiner_sq r hA hB,
    rectHSNorm_intertwiner_spectral_sq r hA hB, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖ ^ 2 *
        (C * (hA.eigenvalues i - hB.eigenvalues j) ^ 2) :=
      mul_le_mul_of_nonneg_left (hfg i j) (sq_nonneg _)
    _ = _ := by ring

theorem rectHSNorm_cfc_intertwiner_le_of_spectral_bound (r : Nat)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (f g : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hfg : ∀ i j, |f (hA.eigenvalues i) - g (hB.eigenvalues j)| ≤
      L * |hA.eigenvalues i - hB.eigenvalues j|) (X : Matrix ι κ ℂ) :
    rectHSNorm r (cfc f A * X - X * cfc g B) ≤
      L * rectHSNorm r (A * X - X * B) := by
  have hs := rectHSNorm_cfc_intertwiner_sq_le r hA hB f g (L ^ 2) (fun i j => by
    have he := mul_self_le_mul_self (abs_nonneg _) (hfg i j)
    simpa only [← pow_two, mul_pow, sq_abs] using he) X
  have hn := rectHSNorm_nonneg r (cfc f A * X - X * cfc g B)
  have hm := mul_nonneg hL (rectHSNorm_nonneg r (A * X - X * B))
  nlinarith

theorem rectHSNorm_cfc_intertwiner_le (r : Nat)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) (X : Matrix ι κ ℂ) :
    rectHSNorm r (cfc f A * X - X * cfc f B) ≤
      L * rectHSNorm r (A * X - X * B) :=
  rectHSNorm_cfc_intertwiner_le_of_spectral_bound r hA hB f f hL
    (fun _ _ => hf _ _) X

theorem rectHSNorm_cfc_intertwiner_le_lipschitz (r : Nat)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (X : Matrix ι κ ℂ) :
    rectHSNorm r (cfc f A * X - X * cfc f B) ≤
      (L : ℝ) * rectHSNorm r (A * X - X * B) := by
  apply rectHSNorm_cfc_intertwiner_le r hA hB f L.coe_nonneg _ X
  intro a b
  simpa only [Real.dist_eq] using hf.dist_le_mul a b

theorem rectHSNorm_cfc_sub_le (r : Nat) {A B : Matrix ι ι ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) :
    rectHSNorm r (cfc f A - cfc f B) ≤ L * rectHSNorm r (A - B) := by
  simpa only [Matrix.mul_one, Matrix.one_mul] using
    rectHSNorm_cfc_intertwiner_le r hA hB f hL hf (1 : Matrix ι ι ℂ)

theorem rectHSNorm_cfc_sub_le_lipschitz (r : Nat) {A B : Matrix ι ι ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    rectHSNorm r (cfc f A - cfc f B) ≤ (L : ℝ) * rectHSNorm r (A - B) := by
  simpa only [Matrix.mul_one, Matrix.one_mul] using
    rectHSNorm_cfc_intertwiner_le_lipschitz r hA hB hf (1 : Matrix ι ι ℂ)

theorem hsNorm_cfc_sub_le {d : Nat} {A B : CMatrix d}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) :
    hsNorm (cfc f A - cfc f B) ≤ L * hsNorm (A - B) :=
  rectHSNorm_cfc_sub_le d hA hB f hL hf

theorem rectHSNorm_cfc_abs_intertwiner_le (r : Nat)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (X : Matrix ι κ ℂ) :
    rectHSNorm r (cfc (abs : ℝ → ℝ) A * X - X * cfc (abs : ℝ → ℝ) B) ≤
      rectHSNorm r (A * X - X * B) := by
  simpa only [one_mul] using rectHSNorm_cfc_intertwiner_le r hA hB abs
    (L := 1) zero_le_one (fun a b => by simpa using abs_abs_sub_abs_le_abs_sub a b) X

theorem rectHSNorm_cfc_abs_sub_le (r : Nat) {A B : Matrix ι ι ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) :
    rectHSNorm r (cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B) ≤
      rectHSNorm r (A - B) := by
  simpa only [Matrix.mul_one, Matrix.one_mul] using
    rectHSNorm_cfc_abs_intertwiner_le r hA hB (1 : Matrix ι ι ℂ)

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixSelfAdjointDilation.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Self-adjoint dilations and rectangular absolute values

For a rectangular matrix X, the self-adjoint dilation has off-diagonal
blocks X and X*. Its absolute value has diagonal blocks |X*| and |X|.
All Hilbert--Schmidt norms retain the original normalization.
-/

namespace MIPStar.Connes.AltPort

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrix_fromBlocks_diagonal_nonneg {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ Matrix.fromBlocks A 0 0 B := by
  have hpA := Matrix.nonneg_iff_posSemidef.mp hA
  have hpB := Matrix.nonneg_iff_posSemidef.mp hB
  apply Matrix.nonneg_iff_posSemidef.mpr
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hpA.isHermitian.fromBlocks (by simp) hpB.isHermitian) fun x => ?_
  simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks,
    Function.comp_def] using add_nonneg
      (hpA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hpB.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

omit [DecidableEq ι] [DecidableEq κ] in
theorem rectHSNorm_fromBlocks_sq (r : Nat) (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    rectHSNorm r (Matrix.fromBlocks A B C D) ^ 2 =
      rectHSNorm r A ^ 2 + rectHSNorm r B ^ 2 +
        rectHSNorm r C ^ 2 + rectHSNorm r D ^ 2 := by
  simp only [rectHSNorm_sq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Finset.sum_add_distrib]
  ring

noncomputable def matrixSelfAdjointDilation (X : Matrix ι κ ℂ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 0 X Xᴴ 0

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem matrixSelfAdjointDilation_isHermitian (X : Matrix ι κ ℂ) :
    Matrix.IsHermitian (matrixSelfAdjointDilation X) :=
  (Matrix.isHermitian_zero (n := ι) (α := ℂ)).fromBlocks rfl Matrix.isHermitian_zero

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem matrixSelfAdjointDilation_sub (X Y : Matrix ι κ ℂ) :
    matrixSelfAdjointDilation (X - Y) =
      matrixSelfAdjointDilation X - matrixSelfAdjointDilation Y := by
  ext (i | i) (j | j) <;> simp [matrixSelfAdjointDilation]

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrixSelfAdjointDilation_sq (X : Matrix ι κ ℂ) :
    matrixSelfAdjointDilation X * matrixSelfAdjointDilation X =
      Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  simp [matrixSelfAdjointDilation, Matrix.fromBlocks_multiply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem rectHSNorm_selfAdjointDilation_sq (r : Nat) (X : Matrix ι κ ℂ) :
    rectHSNorm r (matrixSelfAdjointDilation X) ^ 2 = 2 * rectHSNorm r X ^ 2 := by
  rw [matrixSelfAdjointDilation, rectHSNorm_fromBlocks_sq]
  simp only [rectHSNorm_zero, rectHSNorm_conjTranspose]
  ring

noncomputable def matrixRectAbs (X : Matrix ι κ ℂ) : Matrix κ κ ℂ := CFC.sqrt (Xᴴ * X)

omit [DecidableEq ι] in
theorem matrixRectAbs_nonneg (X : Matrix ι κ ℂ) : 0 ≤ matrixRectAbs X := CFC.sqrt_nonneg _

omit [DecidableEq ι] in
theorem matrixRectAbs_mul_self (X : Matrix ι κ ℂ) :
    matrixRectAbs X * matrixRectAbs X = Xᴴ * X :=
  CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg

theorem matrixRectAbs_eq_cfcAbs (X : Matrix ι ι ℂ) : matrixRectAbs X = CFC.abs X := rfl

theorem matrixSelfAdjointDilation_abs (X : Matrix ι κ ℂ) :
    CFC.abs (matrixSelfAdjointDilation X) =
      Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X) := by
  rw [CFC.abs]
  apply CFC.sqrt_unique
  · rw [(matrixSelfAdjointDilation_isHermitian X).isSelfAdjoint.star_eq,
      matrixSelfAdjointDilation_sq]
    simp [Matrix.fromBlocks_multiply, matrixRectAbs_mul_self]
  · exact matrix_fromBlocks_diagonal_nonneg (matrixRectAbs_nonneg Xᴴ) (matrixRectAbs_nonneg X)

theorem matrixSelfAdjointDilation_cfc_abs (X : Matrix ι κ ℂ) :
    cfc (abs : ℝ → ℝ) (matrixSelfAdjointDilation X) =
      Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X) := by
  have he := CFC.abs_eq_cfc_norm (matrixSelfAdjointDilation X)
    (matrixSelfAdjointDilation_isHermitian X)
  simpa only [Real.norm_eq_abs, matrixSelfAdjointDilation_abs] using he.symm

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixArakiYamagami.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# The Araki--Yamagami Hilbert--Schmidt inequality

The scalar absolute value is 1-Lipschitz on the real line. Applying
the self-adjoint functional-calculus estimate to the two dilations
controls the sum of the left and right absolute-value distances.
Discarding the first nonnegative summand gives ALT (2.6), including
rectangular matrices with the original normalization.
-/

namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem rectHSNorm_rectAbs (r : Nat) (X : Matrix ι κ ℂ) :
    rectHSNorm r (matrixRectAbs X) = rectHSNorm r X := by
  have hsa := IsSelfAdjoint.of_nonneg (matrixRectAbs_nonneg X)
  rw [rectHSNorm_eq_sqrt_gram r (matrixRectAbs X), ← Matrix.star_eq_conjTranspose,
    hsa.star_eq, matrixRectAbs_mul_self, ← rectHSNorm_eq_sqrt_gram r X]

theorem matrixSelfAdjointDilation_abs_sub (X Y : Matrix ι κ ℂ) :
    cfc (abs : ℝ → ℝ) (matrixSelfAdjointDilation X) -
      cfc (abs : ℝ → ℝ) (matrixSelfAdjointDilation Y) =
      Matrix.fromBlocks (matrixRectAbs Xᴴ - matrixRectAbs Yᴴ) 0 0
        (matrixRectAbs X - matrixRectAbs Y) := by
  simp [matrixSelfAdjointDilation_cfc_abs, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

theorem rectHSNorm_rectAbs_pair_sub_sq_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (matrixRectAbs Xᴴ - matrixRectAbs Yᴴ) ^ 2 +
      rectHSNorm r (matrixRectAbs X - matrixRectAbs Y) ^ 2 ≤
      2 * rectHSNorm r (X - Y) ^ 2 := by
  have hl := rectHSNorm_cfc_abs_sub_le r (matrixSelfAdjointDilation_isHermitian X)
    (matrixSelfAdjointDilation_isHermitian Y)
  have hs := mul_self_le_mul_self (rectHSNorm_nonneg r _) hl
  simp only [← pow_two] at hs
  rw [matrixSelfAdjointDilation_abs_sub, ← matrixSelfAdjointDilation_sub,
    rectHSNorm_selfAdjointDilation_sq, rectHSNorm_fromBlocks_sq] at hs
  simpa only [rectHSNorm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hs

theorem rectHSNorm_rectAbs_sub_sq_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (matrixRectAbs X - matrixRectAbs Y) ^ 2 ≤
      2 * rectHSNorm r (X - Y) ^ 2 := by
  have hs := rectHSNorm_rectAbs_pair_sub_sq_le r X Y
  nlinarith [sq_nonneg (rectHSNorm r (matrixRectAbs Xᴴ - matrixRectAbs Yᴴ))]

theorem rectHSNorm_rectAbs_sub_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (matrixRectAbs X - matrixRectAbs Y) ≤
      Real.sqrt 2 * rectHSNorm r (X - Y) := by
  have hs := rectHSNorm_rectAbs_sub_sq_le r X Y
  have hn := rectHSNorm_nonneg r (matrixRectAbs X - matrixRectAbs Y)
  have hm := mul_nonneg (Real.sqrt_nonneg 2) (rectHSNorm_nonneg r (X - Y))
  have he : (Real.sqrt 2 * rectHSNorm r (X - Y)) ^ 2 = 2 * rectHSNorm r (X - Y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

theorem hsNorm_cfcAbs_sub_sq_le {d : Nat} (X Y : CMatrix d) :
    hsNorm (CFC.abs X - CFC.abs Y) ^ 2 ≤ 2 * hsNorm (X - Y) ^ 2 :=
  rectHSNorm_rectAbs_sub_sq_le d X Y

theorem hsNorm_cfcAbs_sub_le {d : Nat} (X Y : CMatrix d) :
    hsNorm (CFC.abs X - CFC.abs Y) ≤ Real.sqrt 2 * hsNorm (X - Y) :=
  rectHSNorm_rectAbs_sub_le d X Y

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixExactIntertwiner.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Functional calculus across rectangular intertwiners

An exact intertwiner between Hermitian matrices intertwines every real
function on their finite spectra. No global continuity is required.
-/

namespace MIPStar.Connes.AltPort

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem matrixIntertwinerBasis_eq_zero (U : Matrix.unitaryGroup ι ℂ)
    (V : Matrix.unitaryGroup κ ℂ) {X : Matrix ι κ ℂ}
    (hX : matrixIntertwinerBasis U V X = 0) : X = 0 := by
  apply (rectHSNorm_eq_zero_iff (by decide : 0 < 1) X).mp
  rw [← rectHSNorm_intertwiner_basis 1 U V X, hX, rectHSNorm_zero]

theorem matrix_cfc_intertwine {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (f : ℝ → ℝ) (X : Matrix ι κ ℂ) (hX : A * X = X * B) :
    cfc f A * X = X * cfc f B := by
  have hidA : cfc (fun t : ℝ => t) A = A := cfc_id ℝ A
  have hidB : cfc (fun t : ℝ => t) B = B := cfc_id ℝ B
  have hd : Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X -
      matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X *
      Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) = 0 := by
    rw [← matrixIntertwinerBasis_cfc hA hB (fun t => t) (fun t => t), hidA, hidB, hX, sub_self]
    simp [matrixIntertwinerBasis]
  apply sub_eq_zero.mp
  apply matrixIntertwinerBasis_eq_zero hA.eigenvectorUnitary hB.eigenvectorUnitary
  rw [matrixIntertwinerBasis_cfc hA hB]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
  by_cases hab : hA.eigenvalues i = hB.eigenvalues j
  · rw [hab, mul_comm, sub_self]
  · have hij := congrFun (congrFun hd i) j
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hij
    have hn : (hA.eigenvalues i : ℂ) - (hB.eigenvalues j : ℂ) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hab)
    have hz : matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j = 0 := by
      apply (mul_eq_zero.mp (show ((hA.eigenvalues i : ℂ) - (hB.eigenvalues j : ℂ)) *
        matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j = 0 from ?_)).resolve_left hn
      simpa only [sub_mul, mul_comm (hB.eigenvalues j : ℂ)] using hij
    rw [hz, mul_zero, zero_mul, sub_self]

end MIPStar.Connes.AltPort
