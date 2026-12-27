module

public import Internality.NegativePartCompat

/-! The inherited operator order of a norm-closed star subalgebra is its star order.
This supplies the 4.28 version of the more recent subalgebra instance. -/

@[expose] public section
namespace MIPStar.Connes.AltInternality

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A closed unital star subalgebra of a C-star algebra inherits the star order.
Apply the real square root by continuous functional calculus in the subalgebra. -/
theorem closedSubalgebraOrder (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)] :
    StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' ?_ ?_
  · intro x y h z
    exact IsOrderedAddMonoid.add_le_add_right x.val y.val h z.val
  intro x
  constructor
  · intro h
    have hx : 0 ≤ x.val := h
    have hs : IsSelfAdjoint x := Subtype.ext hx.isSelfAdjoint
    have he : (cfc Real.sqrt x : S).val = CFC.sqrt x.val := by
      rw [CFC.sqrt_eq_real_sqrt _ hx, cfcₙ_eq_cfc]
      exact S.subtype.map_cfc Real.sqrt x (by fun_prop) continuous_subtype_val
        hs hx.isSelfAdjoint
    refine ⟨cfc Real.sqrt x, Subtype.ext ?_⟩
    change x.val = star (cfc Real.sqrt x : S).val * (cfc Real.sqrt x : S).val
    rw [he, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hx]
  · rintro ⟨y, rfl⟩
    exact star_mul_self_nonneg y.val

end MIPStar.Connes.AltInternality
