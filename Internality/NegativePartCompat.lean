module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

@[expose] public section
namespace MIPStar.Connes.AltInternality

variable {A : Type*} [CStarAlgebra A]

/-- The negative part of a self-adjoint element stays in a closed star subalgebra.
This supplies the relevant special case of the newer functional calculus API. -/
theorem negPart_mem_closed {S : StarSubalgebra ℂ A} [IsClosed (S : Set A)]
    {a : A} (ha : a ∈ S) (hs : IsSelfAdjoint a) : a⁻ ∈ S := by
  let x : S := ⟨a, ha⟩
  have hx : IsSelfAdjoint x := Subtype.ext hs
  have he : S.subtype (cfc (·⁻ : ℝ → ℝ) x) = cfc (·⁻ : ℝ → ℝ) a :=
    S.subtype.map_cfc (·⁻ : ℝ → ℝ) x (by fun_prop) continuous_subtype_val hx hs
  rw [CFC.negPart_def, cfcₙ_eq_cfc, ← he]
  exact (cfc (·⁻ : ℝ → ℝ) x).property

end MIPStar.Connes.AltInternality
