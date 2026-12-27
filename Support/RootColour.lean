import Support.RootChart

/-! Binary matrices with a common coefficient in a possibly
noncommutative binary algebra. Restrict rows to include the extra
one-dimensional source in the stabilizer case. -/
noncomputable section
namespace RootColour
open Matrix
variable {I J K R : Type} [Ring R] [Algebra (ZMod 2) R]

def tint (f : J → I) (r : R) : Matrix I I (ZMod 2) →+ Matrix J I R where
  toFun X := Matrix.of fun i j => r * algebraMap (ZMod 2) R (X (f i) j)
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp [mul_add]

theorem mul [Fintype I] (f : J → I) (r s : R) (X Y : Matrix I I (ZMod 2)) :
    tint f r X * tint id s Y = tint f (r*s) (X*Y) := by
  ext i j
  simp only [Matrix.mul_apply,tint,AddMonoidHom.coe_mk,ZeroHom.coe_mk,of_apply,
    id_eq,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul,mul_assoc r,← mul_assoc (algebraMap _ _ _),Algebra.commutes]
  simp only [mul_assoc]

theorem entry (f : J → I) (r : R) (X : Matrix I I (ZMod 2)) (i : J) (j : I) :
    tint f r X i j = 0 ∨ tint f r X i j = r := by
  change r * algebraMap (ZMod 2) R (X (f i) j) = 0 ∨ _
  change _ ∨ r * algebraMap (ZMod 2) R (X (f i) j) = r
  have e : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases e (X (f i) j) with h|h <;> simp [h]

theorem single [DecidableEq I] [DecidableEq J] (f : J ↪ I)
    (r : R) (i : J) (j : I) :
    tint f r (Matrix.single (f i) j 1) = Matrix.single i j r := by
  ext a b
  by_cases h : i = a <;> by_cases e : j = b <;> simp [tint,Matrix.single_apply,h,e]

end RootColour
