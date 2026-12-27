import FiniteModules.Direct
import FiniteModules.Internals

/-! The host statement without external hypotheses. -/
namespace FiniteModules

theorem stageB_perfect : Attained := attained_of_alt Internal.alt

theorem stageB : MIPStar.HaltingReducesToQValueGap := stageB_perfect.to_gap

#print stageB
end FiniteModules
