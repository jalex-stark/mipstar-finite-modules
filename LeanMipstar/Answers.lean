import LeanMipstar.Game.Basic

/-! Answers of bounded length, as bit strings. -/
namespace MIPStar

/-- Answers of length at most `T`: bit strings `Fin k → Bool` with `k ≤ T`. -/
abbrev Ans (T : ℕ) := Σ k : Fin (T + 1), (Fin k → Bool)

/-- The answer as a list of bits. -/
def Ans.toList {T : ℕ} (a : Ans T) : List Bool := List.ofFn a.2

namespace Typed

theorem detAnsToList_injective {T : ℕ} : Function.Injective (Ans.toList : Ans T → List Bool) := by
  rintro ⟨k, f⟩ ⟨k', f'⟩ h
  obtain ⟨hk, hf⟩ := Sigma.mk.inj_iff.mp (List.ofFn_inj'.mp h)
  have : k = k' := Fin.ext hk
  subst this
  exact Sigma.ext rfl hf

theorem length_ansToList {T : ℕ} (a : Ans T) : a.toList.length ≤ T := by
  simp only [Ans.toList, List.length_ofFn]; omega

end Typed
end MIPStar
