import Support.SliceFrames

/-!
# A common weighted spectral cut for context tests

The unitary covariance, mirror and selection arguments adapt the local
Connes/Cut/Common proof and Gao–Yu–Zhi's ThomGame/Analysis/
MatrixCommonSpectralCut.lean and PositiveThresholdSelection.lean,
revision 714041680d5a7125d0f475d63241e433fce65713.
All costs are integrated with arbitrary nonnegative weights before the
single selection. The endpoint includes a zero budget.
-/
namespace Slice

open MIPStar.Connes.AltPort Matrix MeasureTheory Finset
open Set (Ioi)
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d k : ℕ}

/-- Passing from T to its left absolute value preserves all residual norms. -/
theorem weighted_norm (T : Matrix (Fin d) (Fin k) ℂ) (Z : CMatrix d) :
    rectHSNorm 1 (Z * matrixRectAbs Tᴴ) = rectHSNorm 1 (Z * T) := by
  have hA := (matrixRectAbs_isHermitian Tᴴ).eq
  have hc : (matrixRectAbs Tᴴ * Zᴴ)ᴴ * (matrixRectAbs Tᴴ * Zᴴ) =
      (Tᴴ * Zᴴ)ᴴ * (Tᴴ * Zᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc (matrixRectAbs Tᴴ) (matrixRectAbs Tᴴ),
      matrixRectAbs_mul_self, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← rectHSNorm_conjTranspose, conjTranspose_mul, hA, rectHSNorm_eq_sqrt_gram, hc,
    ← rectHSNorm_eq_sqrt_gram, ← conjTranspose_mul, rectHSNorm_conjTranspose]

/-- The adjoint of the rectangular intertwining error is converted by both
unitaries, so the mirror need not be self-adjoint. -/
theorem weighted_comm (T : Matrix (Fin d) (Fin k) ℂ)
    (U : UnitaryMatrix d) (V : UnitaryMatrix k) :
    rectHSNorm 1 (matrixRectAbs Tᴴ * U.val - U.val * matrixRectAbs Tᴴ) ≤
      Real.sqrt 2 * rectHSNorm 1 (U.val * T - T * V.val) := by
  have h := rectHSNorm_rectAbs_sub_le 1 (Tᴴ * U.val) (V.val * Tᴴ)
  have ht : V.val * (U.val * T - T * V.val)ᴴ * U.val = V.val * Tᴴ - Tᴴ * U.val := by
    have hu : U.valᴴ * U.val = 1 := U.prop.1
    have hv : V.val * V.valᴴ = 1 := V.prop.2
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.mul_sub,
      Matrix.sub_mul, ← Matrix.mul_assoc V.val V.valᴴ, hv, Matrix.one_mul,
      Matrix.mul_assoc V.val, Matrix.mul_assoc Tᴴ, hu, Matrix.mul_one]
  rw [matrixRectAbs_unitary_left, rectHSNorm_sub_comm 1 (Tᴴ * U.val), ← ht,
    rectHSNorm_two_unitaries, rectHSNorm_conjTranspose] at h
  rwa [← rectHSNorm_unitary_mul 1 U, Matrix.mul_sub,
    ← matrixRectAbs_unitary_right_intertwine] at h

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def cost (U : I → UnitaryMatrix d) (Z : J → CMatrix d)
    (w : I → ℝ) (b : J → ℝ) (P : CMatrix d) : ℝ :=
  (∑ i, w i * rectHSNorm 1 (P * (U i).val - (U i).val * P) ^ 2) +
    ∑ j, b j * rectHSNorm 1 (Z j * P) ^ 2

noncomputable def budget (T : Matrix (Fin d) (Fin k) ℂ)
    (U : I → UnitaryMatrix d) (V : I → UnitaryMatrix k)
    (Z : J → CMatrix d) (w : I → ℝ) (b : J → ℝ) : ℝ :=
  (∑ i, w i * (2 * Real.sqrt 2 * rectHSNorm 1 ((U i).val * T - T * (V i).val))) +
    ∑ j, b j * rectHSNorm 1 (Z j * T) ^ 2

/-- The first moment of the mirror errors controls the *sum* of the
squared commutator errors. No bound on the number of names is needed. -/
theorem integrated (T : Matrix (Fin d) (Fin k) ℂ)
    (U : I → UnitaryMatrix d) (V : I → UnitaryMatrix k)
    (Z : J → CMatrix d) (w : I → ℝ) (b : J → ℝ)
    (hT : rectHSNorm 1 T = 1) (hw : ∀ i, 0 ≤ w i) :
    let A := matrixRectAbs Tᴴ
    IntegrableOn (fun s => cost U Z w b (matrixSquareSpectralCut A s)) (Ioi (0 : ℝ)) ∧
      (∫ s in Ioi (0 : ℝ), cost U Z w b (matrixSquareSpectralCut A s)) ≤ budget T U V Z w b := by
  let A := matrixRectAbs Tᴴ
  have ha : rectHSNorm 1 A = 1 := by
    dsimp only [A]
    rw [rectHSNorm_rectAbs, rectHSNorm_conjTranspose, hT]
  have hA : IsHermitian A := matrixRectAbs_isHermitian _
  have hf (i : I) := ((matrixSquareSpectralCut_intertwiner_integrable hA hA
    (U i).val).integrableOn (s := Ioi (0 : ℝ))).const_mul (w i)
  have hg (j : J) := (matrixSquareSpectralCut_weighted_integrableOn hA (Z j)).const_mul (b j)
  have hf' := integrable_finset_sum univ (fun i _ => hf i)
  have hg' := integrable_finset_sum univ (fun j _ => hg j)
  exact ⟨hf'.add hg', by
    unfold cost budget
    rw [integral_add hf' hg', integral_finset_sum univ (fun i _ => hf i),
      integral_finset_sum univ (fun j _ => hg j)]
    have hn (j : J) : rectHSNorm 1 (Z j * A) = rectHSNorm 1 (Z j * T) := weighted_norm T (Z j)
    simp only [integral_const_mul, matrixSquareSpectralCut_weighted_integral hA, hn]
    refine add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)) le_rfl
    refine (setIntegral_le_integral
      (matrixSquareSpectralCut_intertwiner_integrable hA hA (U i).val)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans
      ((matrixSquareSpectralCut_unitary_coarea hA (U i)).trans ?_)
    rw [ha, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_comm T (U i) (V i)) (by norm_num)⟩

/-- A positive threshold with nonzero range. Equality in the integrated
estimate forces equality almost everywhere and hence on a positive mass cut. -/
theorem cut (T : Matrix (Fin d) (Fin k) ℂ)
    (U : I → UnitaryMatrix d) (V : I → UnitaryMatrix k)
    (Z : J → CMatrix d) (w : I → ℝ) (b : J → ℝ)
    (hT : rectHSNorm 1 T = 1) (hw : ∀ i, 0 ≤ w i) :
    ∃ s > 0, ∃ P : CMatrix d, P = matrixSquareSpectralCut (matrixRectAbs Tᴴ) s ∧
      P ≠ 0 ∧ IsStarProjection P ∧ cost U Z w b P ≤ budget T U V Z w b * rectHSNorm 1 P ^ 2 := by
  let A := matrixRectAbs Tᴴ
  let K := budget T U V Z w b
  let P := matrixSquareSpectralCut A
  have ha : rectHSNorm 1 A = 1 := by
    dsimp only [A]
    rw [rectHSNorm_rectAbs, rectHSNorm_conjTranspose, hT]
  have hA : IsHermitian A := matrixRectAbs_isHermitian _
  have hm : IntegrableOn (fun s => rectHSNorm 1 (P s)^2) (Ioi (0 : ℝ)) := by
    simpa only [Matrix.one_mul] using
      matrixSquareSpectralCut_weighted_integrableOn hA (1 : CMatrix d)
  obtain ⟨hf, hint⟩ := integrated T U V Z w b hT hw
  have hmass : (∫ s in Ioi (0 : ℝ), rectHSNorm 1 (P s)^2) = 1 := by
    rw [matrixSquareSpectralCut_mass_integral hA, ha, one_pow]
  by_contra hn
  have ht : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 < s :=
    ae_restrict_mem measurableSet_Ioi
  have hp : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      K * rectHSNorm 1 (P s)^2 ≤ cost U Z w b (P s) := by
    filter_upwards [ht] with s hs
    by_cases hz : P s = 0
    · simp [hz, cost]
    exact le_of_not_ge fun he =>
      hn ⟨s, hs, P s, rfl, hz, matrixSquareSpectralCut_isStarProjection hA s, he⟩
  have hle := integral_mono_ae (hm.const_mul K) hf hp
  have he := (integral_eq_iff_of_ae_le (hm.const_mul K) hf hp).mp
    (le_antisymm hle (by rw [integral_const_mul, hmass, mul_one]; exact hint))
  have hz : (fun s => rectHSNorm 1 (P s)^2) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [ht, he] with s hs heq
    have hpz : P s = 0 := by
      by_contra hne
      exact hn ⟨s, hs, P s, rfl, hne, matrixSquareSpectralCut_isStarProjection hA s, heq.ge⟩
    simp [hpz]
  have hi := integral_congr_ae hz
  simp only [hmass, Pi.zero_apply, integral_zero] at hi
  exact one_ne_zero hi


end Slice
