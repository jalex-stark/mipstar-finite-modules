module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-! Bundle the operator norm for matrices indexed by any finite type. -/
@[expose] public section
namespace MIPStar.Connes.AltInternality.MatrixIndexCompat

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

noncomputable section

scoped instance operatorCStarAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι] :
    CStarAlgebra (Matrix ι ι ℂ) := {}

end
end MIPStar.Connes.AltInternality.MatrixIndexCompat
