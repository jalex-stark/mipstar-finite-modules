import LeanMipstar.Machine.Basic
import LeanMipstar.Tables.Inputs

/-!
# Executing sampler queries for `def:sampler`

Search for a halted configuration. This evaluates a sampler given its program and arguments
without assuming a time bound is computable in advance.
-/

namespace MIPStar.Tables

open Machine

/-- Output on a terminating input in `def:sampler`, with an unused default clock on divergence. -/
noncomputable def result (P : Flat) (xs : List (List Bool)) : List Bool :=
  outputAt P xs (time P (init xs)).toNat

/-- The answer at any halting clock agrees with the answer in `def:sampler`. -/
theorem result_eq {P : Flat} {xs : List (List Bool)} {t : ℕ}
    (h : HaltsWithin P (init xs) t) : result P xs = outputAt P xs t := by
  have hf := time_lt_top_iff.mpr ⟨t, h⟩
  have ht := haltsWithin_time (ENat.coe_toNat hf.ne).symm
  unfold result outputAt
  rw [run_eq_run_of_haltsWithin ht h]

/-- The bounded search step for reading a machine output in `def:sampler`. -/
def tryRun (P : Flat) (xs : List (List Bool)) (t : ℕ) : Option (List Bool) :=
  if HaltsWithin P (init xs) t then some (outputAt P xs t) else none

open Primrec in
theorem primrec_tryRun :
    Primrec fun p : Flat × List (List Bool) × ℕ => tryRun p.1 p.2.1 p.2.2 := by
  refine (Primrec.cond haltsWithin_primrec (option_some.comp outputAt_primrec)
    (const none)).of_eq ?_
  intro p
  by_cases h : HaltsWithin p.1 (init p.2.1) p.2.2 <;> simp [tryRun, h]

theorem tryRun_mem {P : Flat} {xs : List (List Bool)} {t : ℕ} {w : List Bool} :
    w ∈ tryRun P xs t ↔ HaltsWithin P (init xs) t ∧ result P xs = w := by
  unfold tryRun
  split
  · rename_i h
    simp [h, result_eq h, eq_comm]
  · rename_i h
    simp [h]

/-- Unbounded interpreter for `def:sampler` with domain exactly the halting inputs. -/
theorem result_search (P : Flat) (xs : List (List Bool)) (w : List Bool) :
    w ∈ Nat.rfindOpt (tryRun P xs) ↔ time P (init xs) < ⊤ ∧ result P xs = w := by
  rw [Nat.rfindOpt_mono, time_lt_top_iff]
  · simp only [tryRun_mem, exists_and_right]
  · intro a m n h ha
    obtain ⟨hm, he⟩ := tryRun_mem.mp ha
    exact tryRun_mem.mpr ⟨hm.mono h, he⟩

open Computable in
/-- Uniformly compute outputs of `def:sampler` on any effective family of halting inputs. -/
theorem computable_result {α : Type} [Primcodable α] {P : α → Flat}
    {xs : α → List (List Bool)} (hp : Computable P) (hx : Computable xs)
    (ht : ∀ i, time (P i) (init (xs i)) < ⊤) :
    Computable fun i => result (P i) (xs i) := by
  have h : Computable₂ fun i => tryRun (P i) (xs i) :=
    (primrec_tryRun.to_comp.comp ((hp.comp fst).pair ((hx.comp fst).pair snd))).to₂
  exact (Partrec.rfindOpt h).of_eq_tot fun i => (result_search _ _ _).mpr ⟨ht i, rfl⟩

open Primrec in
/-- Decode the little-endian dimension output of `def:sampler`. -/
theorem primrec_bitsVal : Primrec bitsVal := by
  have hb : Primrec₂ Nat.bit := by
    have h : Primrec fun p : Bool × ℕ => 2 * p.2 := nat_mul.comp (const 2) snd
    exact (Primrec.cond fst (succ.comp h) h).to₂.of_eq fun b n => by
      cases b <;> simp [Nat.bit]
  exact list_foldr .id (const 0)
    (hb.comp (fst.comp snd) (snd.comp snd)).to₂

end MIPStar.Tables
