import Support.AxisAction
import Support.RootWindow

/-! The remaining quantitative group problem lives entirely on
elementary matrices over the prescribed binary algebra. -/
noncomputable section
namespace RootWindow
open Sec7 Filter Improve.Bit Improve.Bit.Canonical Sec5.Linearize
open scoped Classical
set_option maxHeartbeats 4000000
variable {m : ℕ} {Y O : Type} [Fintype Y] [Finite O] (a : Index m)
    (eqs : O → List Y × Option (List Y))
    (k : ℕ) {τ β B : ℝ}

abbrev globalList (m : ℕ) :=
  FreeGroup.lift (Axial.standard eqs) ∘ Decompose.signed (Letter m Y)

abbrev stabilizingList :=
  FreeGroup.lift (Axial.standard eqs) ∘ Stabilizer.subgen (test Y a)

end RootWindow
