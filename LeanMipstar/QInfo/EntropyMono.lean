import LeanMipstar.QInfo.EntropyRel

/-!
# Monotonicity of relative entropy under partial trace (named hypothesis)

BVY (anchoring-arxiv.tex, Section 4.1) cite monotonicity of the quantum relative entropy
under partial trace as an outside result. Following the project rules it is stated here as a
`Prop`, to be proved later without touching the entropy files.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

/-- Monotonicity of quantum relative entropy under the partial trace over the second factor:
`D(tr_B ρ ‖ tr_B σ) ≤ D(ρ ‖ σ)` for all density matrices on all finite bipartite spaces.
This is an outside result in the paper; it is stated here as a named hypothesis. -/
def RelEntropyMonotone : Prop :=
  ∀ (ιA ιB : Type) [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ), IsDensity ρ → IsDensity σ →
    relEnt (traceB ρ) (traceB σ) ≤ relEnt ρ σ

end MIPStar.QInfo
