import Support.AxisShape

/-! The only required ambient relator test for completeness can be
made in a single matrix ring over the presented algebra. -/
noncomputable section
namespace Axial
open YesRead Improve.Bit.Canonical Sec5.Linearize

variable {Y O Λ Q H R : Type} {m : ℕ} (eqs : O → List Y × Option (List Y))

def standard (g : Letter m Y) : (Matrix (N m) (N m) (Presented eqs))ˣ :=
  root ((frame m).e.injective.ne g.1.property) (coeff eqs g.2)

end Axial
