module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Star.StarProjection

/-! Matrix projection order, for the 4.28 API. -/
@[expose] public section
namespace MIPStar.Connes.AltInternality

open scoped MatrixOrder ComplexOrder

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {P Q : Matrix κ κ ℂ}

/-- Compress the upper bound by P, then use faithfulness of the Gram matrix. -/
theorem projection_le_iff_mul_eq_right (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ Q * P = P := by
  refine ⟨fun h => ?_, fun e => sub_nonneg.mp (hP.sub_of_mul_eq_right hQ e).nonneg⟩
  have ht := star_left_conjugate_le_conjugate (sub_le_sub_left h (1 : Matrix κ κ ℂ)) P
  have hr : star P * (1 - P) = 0 := by
    rw [hP.isSelfAdjoint.star_eq, mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self]
  rw [hr, zero_mul] at ht
  have hz : (1 - Q) * P = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    change star ((1 - Q) * P) * ((1 - Q) * P) = 0
    refine le_antisymm ?_ (star_mul_self_nonneg _)
    rw [StarMul.star_mul, hQ.one_sub.isSelfAdjoint.star_eq, ← mul_assoc,
      mul_assoc (star P) (1 - Q) (1 - Q), hQ.one_sub.isIdempotentElem.eq]
    exact ht
  rw [sub_mul, one_mul] at hz
  exact (sub_eq_zero.mp hz).symm

theorem projection_le_iff_mul_eq_left (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤ Q ↔ P * Q = P := by
  refine ⟨fun h => ?_, fun e => sub_nonneg.mp (hP.sub_of_mul_eq_left hQ e).nonneg⟩
  simpa only [StarMul.star_mul, hQ.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] using
    congrArg star ((projection_le_iff_mul_eq_right hP hQ).mp h)

end MIPStar.Connes.AltInternality
