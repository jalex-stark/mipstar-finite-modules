import LeanMipstar.Machine.Poly.List

/-!
# Transfer to flat machines

`PolyTime.flat`: a polynomial-time function is computed by a flat program, started at
program counter `0` with the input in register `0` and all other registers empty, which halts
within `c * (dsize x + 1) ^ c` steps with the output in register `0`.
`PolyTime.flat_init` is the same statement for the standard initial configuration `init`.
-/

namespace MIPStar

namespace Machine

open Function Prog

variable {α β : Type*} [DEnc α] [DEnc β]

/-- **Flat transfer.** A polynomial-time function is computed by a flat program in polynomial
time, from any store with the input in register `0` and every other register empty. -/
theorem PolyTime.flat {f : α → β} (hf : PolyTime f) : ∃ (P : Flat) (c : ℕ), ∀ (x : α)
    (σ : Store), σ 0 = (toDat x).ser → (∀ r, r ≠ 0 → σ r = []) →
    HaltsWithin P ⟨0, σ⟩ (c * (dsize x + 1) ^ c) ∧
      (run P (c * (dsize x + 1) ^ c) ⟨0, σ⟩).st 0 = (toDat (f x)).ser := by
  obtain ⟨p, c, h⟩ := hf
  refine ⟨compile p, c, fun x σ h0 hs => ?_⟩
  have hr := h x σ h0 fun r _ hr => hs r hr
  exact ⟨hr.haltsWithin_compile, by rw [hr.run_compile]; simp⟩

/-- **Flat transfer** from the standard initial configuration `init [ser x]`. -/
theorem PolyTime.flat_init {f : α → β} (hf : PolyTime f) : ∃ (P : Flat) (c : ℕ), ∀ x : α,
    HaltsWithin P (init [(toDat x).ser]) (c * (dsize x + 1) ^ c) ∧
      (run P (c * (dsize x + 1) ^ c) (init [(toDat x).ser])).st 0 = (toDat (f x)).ser := by
  obtain ⟨P, c, h⟩ := hf.flat
  refine ⟨P, c, fun x => h x _ (by simp [init]) fun r hr => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  simp [init]

end Machine

end MIPStar
