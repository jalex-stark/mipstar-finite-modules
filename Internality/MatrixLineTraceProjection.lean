/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixLineTraceProjection.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import Internality.MatrixSubmoduleTraceProjection
public import Internality.MatrixRectangleLineProjection

/-!
# Ambient and rectangular trace projections onto the same matrix line
-/

@[expose] public section
namespace MIPStar.Connes.AltInternality

variable {d : Nat}

theorem matrixSubmoduleTraceHilbert_singleton (W : CMatrix d) :
    matrixSubmoduleTraceHilbert (ℂ ∙ W) = ℂ ∙ finiteMatrixHilbertEquiv d W := by
  ext z
  constructor
  · intro hz
    change (finiteMatrixHilbertEquiv d).symm z ∈ ℂ ∙ W at hz
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    apply (finiteMatrixHilbertEquiv d).symm.injective
    simpa only [map_smul, LinearEquiv.symm_apply_apply] using hc
  · intro hz
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    change (finiteMatrixHilbertEquiv d).symm z ∈ ℂ ∙ W
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    have h := congrArg (finiteMatrixHilbertEquiv d).symm hc
    simpa only [map_smul, LinearEquiv.symm_apply_apply] using h

variable [NeZero d]

theorem matrixSubmoduleTraceProjection_singleton (W X : CMatrix d) :
    matrixSubmoduleTraceProjection (ℂ ∙ W) X =
      (normalizedTrace (star W * X) / ((hsNorm W ^ 2 : ℝ) : ℂ)) • W := by
  apply (finiteMatrixHilbertEquiv d).injective
  rw [matrixSubmoduleTraceProjection_embedding, map_smul]
  simp only [matrixSubmoduleTraceHilbert_singleton]
  rw [Submodule.starProjection_singleton]
  simp only [RCLike.ofReal_eq_complex_ofReal, finiteMatrixHilbert_inner, finiteMatrixHilbert_norm]

theorem matrixRectangleLineProjection_apply_matrix (P Q W X : CMatrix d)
    (hWl : P * W = W) (hWr : W * Q = W) (hXl : P * X = X) (hXr : X * Q = X) :
    (finiteMatrixHilbertEquiv d).symm
      ((matrixRectangleLineProjection P Q W hWl hWr) (matrixRectangleVector P Q X hXl hXr)).val =
        matrixSubmoduleTraceProjection (ℂ ∙ W) X := by
  rw [matrixSubmoduleTraceProjection_singleton]
  change (finiteMatrixHilbertEquiv d).symm
    (((ℂ ∙ matrixRectangleVector P Q W hWl hWr).starProjection
      (matrixRectangleVector P Q X hXl hXr)).val) = _
  rw [Submodule.starProjection_singleton]
  rw [Submodule.coe_smul_of_tower, map_smul, matrixRectangleVector_norm,
    RCLike.ofReal_eq_complex_ofReal]
  rfl

end MIPStar.Connes.AltInternality
