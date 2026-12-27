import Support.AxisLaws
import Support.AxisShape

/-! Actual elementary axes satisfy the finite table over every
associative algebra over F, without commuting its coefficients. -/
noncomputable section
namespace Axial
open YesRead RootSOS
variable {R F A G : Type} [Ring R] [Field F] [Group G] [DecidableEq A] [Fintype A]

theorem reverse {x y : F → G} (p : Pair x y) : Pair y x := by
  rcases p with h|⟨z,add,l,r,e⟩
  · exact .inl fun i j => (h j i).symm
  refine .inr ⟨fun i => z (-i),?_,fun i => r (-i),fun i => l (-i),?_⟩
  · intro i j
    simp only [neg_add,add]
  · intro i j
    have zero : z 0 = 1 := by
      have he := add 0 0
      rw [zero_add] at he
      exact mul_left_cancel (show z 0 * z 0 = z 0 * 1 by rw [← he,mul_one])
    rw [e,mul_comm j i,← mul_assoc,← add,neg_add_cancel,zero,one_mul]

end Axial
