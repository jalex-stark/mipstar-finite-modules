import Support.VanishTests
import Support.PlayGeneral

/-! Eight outcomes carry the two coordinate bits and a third sign. -/
noncomputable section
namespace Joint
abbrev A := Gadget.Site × Bool
def a (x : A) := Vanish.Context.axis Prod.fst false x
def b (x : A) := Vanish.Context.axis Prod.fst true x
def g (x : A) := x.2

variable {n : Type} [Fintype n] [DecidableEq n] (p : Play.PVM A n)

theorem constant (w : Bool) : p.obs (fun _ => w) = Gadget.twist w 1 := by
  cases w
  · exact p.obs_const
  · simp [Play.PVM.obs,Gadget.twist,p.full]

theorem parity : p.obs (Vanish.Context.parity a b g) = p.obs a * p.obs b * p.obs g := by
  rw [p.obs_prod,p.obs_prod]
  rfl

end Joint
