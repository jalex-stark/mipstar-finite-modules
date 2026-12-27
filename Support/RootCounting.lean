import Support.RootScale

/-! The number of axes grows at most linearly in the binary extension
degree. The same quadratic polynomial covers both word lengths. -/
noncomputable section
namespace RootCycle

abbrev Labels (V E Y K : Type) [Field K] [Algebra (ZMod 2) K] :=
  (V ⊕ E) × Option Y × RootFrob.Aut K

theorem bounds {V E Y K : Type} [Fintype V] [Fintype E] [Fintype Y]
    [Field K] [Fintype K] [Algebra (ZMod 2) K] {k m : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) K) (km : k ≤ m)
    (cnt : Fintype.card V + Fintype.card E ≤ 5)
    (big : 4*(5*(Fintype.card Y+1)*m)^2 ≤ Fintype.card K) :
    4*(Fintype.card (Labels V E Y K) : ℝ) ≤ RootScale.bound (Fintype.card Y) m ∧
    ((64*k:ℕ):ℝ) ≤ RootScale.bound (Fintype.card Y) m ∧
    ((k*k:ℕ):ℝ) ≤ RootScale.bound (Fintype.card Y) m ∧
    4*(Fintype.card (Labels V E Y K))^2 ≤ Fintype.card K := by
  have count : Fintype.card (Labels V E Y K) ≤ 5*(Fintype.card Y+1)*m := by
    unfold Labels
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_option,RootFrob.card_eq b,← mul_assoc]
    gcongr
  have sq : m ≤ (m+1)^2 := by nlinarith
  have c : 64 ≤ 100 * (Fintype.card Y + 1) := by omega
  unfold RootScale.bound
  refine ⟨?_,?_,?_,le_trans ?_ big⟩
  · norm_cast
    calc
      _ ≤ 4 * (5*(Fintype.card Y+1)*m) := Nat.mul_le_mul_left _ count
      _ = 20 * (Fintype.card Y+1)*m := by ring
      _ ≤ _ := by gcongr; norm_num
  · exact_mod_cast Nat.mul_le_mul c (km.trans sq)
  · have h := Nat.mul_le_mul km km
    have d : 1 ≤ 100 * (Fintype.card Y + 1) := by omega
    norm_cast
    calc
      _ ≤ m^2 := by simpa [pow_two] using h
      _ = 1 * m^2 := by rw [one_mul]
      _ ≤ _ := by gcongr; omega
  · gcongr

end RootCycle
