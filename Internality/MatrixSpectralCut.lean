/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixSpectralCut.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import Internality.MatrixSpectralEnergy
public import Internality.SpectralProjectionCore

/-!
# Actual matrix spectral projections

Upper spectral cuts use the matrix continuous functional calculus.
Every scalar function is continuous on the finite spectrum, so no
global continuity of the indicator is assumed.
-/

@[expose] public section
namespace MIPStar.Connes.AltInternality

open scoped BigOperators Matrix.Norms.L2Operator

variable {d h : Nat} {X : CMatrix d}

theorem matrixCoordinateEnergy_cfc (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) (f : ℝ → ℝ) :
    matrixCoordinateEnergy U (cfc f X) =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (f (hX.eigenvalues j) - f (hX.eigenvalues i)) ^ 2 := by
  rw [matrix_cfc_conjugate hX f]
  have he := matrixCoordinateEnergy_conjugate hX.eigenvectorUnitary⁻¹ U
    (matrixUnitaryConjugation hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ))))
  simp only [inv_inv, matrixUnitaryConjugation_inv] at he
  exact he.symm.trans (matrixCoordinateEnergy_diagonal _ _)

theorem matrixCoordinateEnergy_spectral (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) :
    matrixCoordinateEnergy U X =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (hX.eigenvalues j - hX.eigenvalues i) ^ 2 := by
  have he : cfc (fun t : ℝ => t) X = X := cfc_id ℝ X
  simpa only [he] using matrixCoordinateEnergy_cfc hX U (fun t => t)

theorem matrixSpectralCut_energy (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) (s : ℝ) :
    matrixCoordinateEnergy U (matrixSpectralCut X s) =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (spectralStep s (hX.eigenvalues j) - spectralStep s (hX.eigenvalues i)) ^ 2 :=
  matrixCoordinateEnergy_cfc hX U _

theorem normalizedTrace_diagonal_real (e : Fin d → ℝ) :
    (normalizedTrace (Matrix.diagonal (fun i => (e i : ℂ)))).re = (∑ i, e i) / d := by
  simp only [normalizedTrace, Matrix.trace_diagonal, Complex.div_natCast_re, Complex.re_sum,
    Complex.ofReal_re]

theorem matrixSpectralCut_trace (hX : Matrix.IsHermitian X) (s : ℝ) :
    (normalizedTrace (matrixSpectralCut X s)).re = (∑ i, spectralStep s (hX.eigenvalues i)) / d := by
  rw [matrixSpectralCut_eq_conjugate hX, matrixUnitaryConjugation_trace, normalizedTrace_diagonal_real]

theorem normalizedTrace_eq_eigenvalue_sum (hX : Matrix.IsHermitian X) :
    (normalizedTrace X).re = (∑ i, hX.eigenvalues i) / d := by
  have he : X = matrixUnitaryConjugation hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := hX.spectral_theorem
  calc
    _ = (normalizedTrace (matrixUnitaryConjugation hX.eigenvectorUnitary
        (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))))).re := congrArg (fun A => (normalizedTrace A).re) he
    _ = _ := by rw [matrixUnitaryConjugation_trace, normalizedTrace_diagonal_real]

end MIPStar.Connes.AltInternality
