import LeanMipstar.ParRep.L42XMain
import LeanMipstar.ParRep.L42YMain
import LeanMipstar.ParRep.L42Assemble
import LeanMipstar.ParRep.L44Weak
import LeanMipstar.ParRep.L51Main
import LeanMipstar.ParRep.L52Main

/-!
# Anchored parallel repetition for entangled games

Bavarian, Vidick and Yuen, `thm:anchorpr_quantum` and `thm:main-informal`.
This closes the chain from the two information estimates through the local unitaries
and the one-coordinate strategy. The constants and the entanglement bound are those
of the existing project statements. No parallel repetition hypothesis is needed.
-/

namespace MIPStar.BVY4

namespace L42

/-- BVY `claim:xi-change-y` from the two information estimates of `claim:xi-change-x`. -/
theorem xiChangeY : XiChangeY := xiChangeY_of xiChangeX

/-- BVY `lem:unitary_bounds`, trace-distance step from `claim:xi-change-y`. -/
theorem xiChangeTrace : XiChangeTrace := xiChangeTrace_of xiChangeY

/-- BVY `lem:unitary_bounds` (line 1069), including both entropy claims. -/
theorem unitaryBounds : UnitaryBounds := unitaryBounds_of_xiChangeTrace xiChangeTrace

end L42

/-- BVY `prop:local_unitaries`. The established weak bad-coordinate count in
`lem:norms-are-close` suffices for this exact conclusion. -/
theorem localUnitaries : LocalUnitaries :=
  L44.localUnitaries_of_unitaryBounds L42.unitaryBounds

/-- BVY `thm:anchorpr_quantum` for every game satisfying the anchoring conditions. -/
theorem anchorPRQuantum : AnchorPRQuantum :=
  L52.anchorPRQuantum_of localUnitaries L51.mainLemma

end MIPStar.BVY4

namespace MIPStar

/-- BVY `thm:anchorpr_quantum` on the explicit anchoring of an arbitrary finite game. -/
theorem anchoredParallelRepetition : AnchoredParallelRepetition :=
  BVY4.anchoredParallelRepetition_of_anchorPRQuantum BVY4.anchorPRQuantum

/-- BVY `thm:main-informal` (line 277), with the exponent in `eq:p`. -/
theorem anchored_value_decay :
    ∃ c : ℝ, 0 < c ∧ c < 1 / (16 * Real.logb 2 (Real.exp 1)) ∧
      ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        (H : Game X Y A B) (α : unitInterval), H.total ≠ 0 → 0 < (α : ℝ) →
        ∀ ε : ℝ, 0 < ε → (H.anchor α).qValue < 1 - ε → ∀ n : ℕ,
          ((H.anchor α).pow n).qValue ≤ anchorBound c α ε n (answerEntropyBound A B) :=
  qValue_anchor_pow_le anchoredParallelRepetition

end MIPStar
