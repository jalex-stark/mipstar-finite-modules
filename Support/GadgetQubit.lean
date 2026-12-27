import Support.GadgetSquare
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! One common qubit supports the auxiliary signs for *all* square tests. -/
namespace Gadget
namespace Qubit
variable {R : Type*} [Ring R]
abbrev Amp (R : Type*) := Matrix (Fin 2) (Fin 2) R

def lift (a : R) : Amp R := !![a,0;0,a]
def X : Amp R := !![0,1;1,0]
def Z : Amp R := !![1,0;0,-1]

local macro "entries" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [lift,X,Z,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.star_apply]))

@[simp] lemma lift_one : lift (1 : R) = 1 := by entries
@[simp] lemma lift_neg (a : R) : lift (-a) = -lift a := by entries
@[simp] lemma lift_add (a b : R) : lift (a+b) = lift a + lift b := by entries
@[simp] lemma lift_mul (a b : R) : lift (a*b) = lift a * lift b := by entries
lemma injective : Function.Injective (lift (R:=R)) :=
  fun _ _ e => congrArg (fun M : Amp R => M 0 0) e

lemma commX (a : R) : Commute (lift a) X := by unfold Commute SemiconjBy; entries
lemma commZ (a : R) : Commute (lift a) Z := by unfold Commute SemiconjBy; entries
lemma anti : (Z : Amp R) * X = -(X*Z) := by entries

variable [StarRing R] {a d : R}
lemma obsX : Obs (X : Amp R) := by constructor <;> entries
lemma obsZ : Obs (Z : Amp R) := by constructor <;> entries
@[simp] lemma lift_star (a : R) : lift (star a) = star (lift a) := by entries
lemma obs (h : Obs a) : Obs (lift a) :=
  ⟨by rw [← lift_mul,h.sq,lift_one], by rw [← lift_star,h.sa]⟩

theorem square_iff (ha : Obs a) (hd : Obs d) :
    Square (lift a) (lift d) ↔ a*d = -(d*a) := by
  refine ⟨fun h => injective (by simpa only [lift_mul,lift_neg] using h.anti),fun h => ?_⟩
  exact Square.make (obs ha) obsX obsZ (obs hd) (commX _) (commZ _) (commX _).symm
    (commZ _).symm (by rw [← lift_mul,h,lift_neg,lift_mul]) anti

end Qubit
end Gadget
