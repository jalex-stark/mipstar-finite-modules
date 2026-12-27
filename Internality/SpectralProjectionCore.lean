/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixSpectralCut.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import Internality.MatrixUnitaryConjugation
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Internality.SpectralStepCoarea

/-!
# Actual matrix spectral projections (energy-independent part)

Upper spectral cuts use the matrix continuous functional calculus.
Every scalar function is continuous on the finite spectrum, so no
global continuity of the indicator is assumed.
-/

@[expose] public section
namespace MIPStar.Connes.AltInternality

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

end MIPStar.Connes.AltInternality
