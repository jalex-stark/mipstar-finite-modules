module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.LinearMap

@[expose] public section
namespace MIPStar.Connes.AltInternality

/-- Restrict a bounded endomorphism to an invariant submodule. -/
def restrictOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {S : Submodule ℂ H} (h : ∀ x ∈ S, T x ∈ S) : S →L[ℂ] S :=
  (T.comp S.subtypeL).codRestrict S (fun x => h x x.property)

end MIPStar.Connes.AltInternality
