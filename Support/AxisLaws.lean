import Support.YesReadBlock
import Support.SosPair

/-! Central word required to retain finite pairs. -/
noncomputable section
namespace Axial
open YesRead RootSOS
variable {F G : Type} [Field F] [Group G]

def center (x y : F → G) (a : F) := comm (x a) (y 1)

lemma central_word {x y : F → G} (p : Pair x y) :
    let z := center x y
    (∀ a b, z (a+b) = z a * z b) ∧
    (∀ a b, z a * x b = x b * z a) ∧
    (∀ a b, z a * y b = y b * z a) ∧
    (∀ a b, x a * y b = z (a*b) * (y b * x a)) := by
  rcases p with h|⟨z,add,l,r,e⟩
  · have c (a) : center x y a = 1 := by
      rw [center,YesRead.comm,h,← mul_assoc,mul_inv_cancel_right,mul_inv_cancel]
    simp only [c,one_mul,mul_one]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,h⟩
  · have c : center x y = z := by
      funext a
      rw [center,YesRead.comm,e,mul_one,← mul_assoc,← mul_assoc,
        mul_inv_cancel_right,mul_inv_cancel_right]
    rw [c]
    exact ⟨add,l,r,e⟩

end Axial
