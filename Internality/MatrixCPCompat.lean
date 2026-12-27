module

public import Internality.MatrixOperatorBounds
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.Matrix.Order

/-! Package the existing operator norm, completeness and C-star identity
as the bundled instance required by completely positive maps in 4.28. -/
@[expose] public section
namespace MIPStar.Connes.AltInternality.CPCompat

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

noncomputable section

/-- This instance is confined to uses of the operator norm. -/
scoped instance operatorCStarAlgebra (d : Nat) : CStarAlgebra (CMatrix d) := {}

end
end MIPStar.Connes.AltInternality.CPCompat
