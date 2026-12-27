/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixALTCorrectionTransfer.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import Internality.ProjectionOrder
public import Internality.MatrixALTProposition3_5
public import Internality.MatrixFiniteResolventRounding

/-!
# Order and rank transfer for ALT's finite-family correction
-/

@[expose] public section
namespace MIPStar.Connes.AltInternality

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Nat}

theorem matrixClosedLowSpectralCut_mono (A : CMatrix d) {s t : ℝ} (hst : s ≤ t) :
    matrixClosedLowSpectralCut A s ≤ matrixClosedLowSpectralCut A t := by
  unfold matrixClosedLowSpectralCut
  apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
  intro x _
  by_cases hs : 0 ≤ x ∧ x ≤ s
  · have ht : 0 ≤ x ∧ x ≤ t := ⟨hs.1, hs.2.trans hst⟩
    simp only [if_pos hs, if_pos ht, le_refl]
  · simp only [if_neg hs]
    split_ifs <;> norm_num

theorem matrixSubprojection_rank_le {P Q : CMatrix d}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q) : P.rank ≤ Q.rank := by
  calc
    P.rank = (P * Q).rank := congrArg Matrix.rank ((projection_le_iff_mul_eq_left hP hQ).mp hPQ).symm
    _ ≤ Q.rank := Matrix.rank_mul_le_right _ _

theorem matrixPartialIsometry_initial_rank_le {V Q : CMatrix d}
    (hV : IsStarProjection (Vᴴ * V)) (hQ : IsStarProjection Q) (hVQ : V * Vᴴ ≤ Q) :
    (Vᴴ * V).rank ≤ Q.rank := by
  have hf := matrixSubprojection_rank_le (matrixPartialIsometry_final_projection hV) hQ hVQ
  simpa only [Matrix.rank_conjTranspose_mul_self, Matrix.rank_self_mul_conjTranspose] using hf

end MIPStar.Connes.AltInternality
