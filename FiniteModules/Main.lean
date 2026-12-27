import FiniteModules.Groups
import FiniteModules.Game

/-! Stage A of the finite-modules reduction. The four general hypotheses
are expanded in Published.lean. No game or group interface remains. -/
namespace FiniteModules

theorem stageA : StageA := of_game build_game

#print stageA
end FiniteModules
