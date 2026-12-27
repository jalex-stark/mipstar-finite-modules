import LeanMipstar.Machine.Defs

/-!
# Basic theory of `step`, `run` and `time`

API (namespace `MIPStar.Machine`):

* `stepD P c := (step P c).getD c` and `run_eq_iterate`, `run_zero`, `run_succ`, `run_succ'`,
  `run_add` (`run P (s + t) c = run P t (run P s c)`).
* `halted_iff`, `Halted` is decided by the program counter alone (`halted_iff_of_pc_eq`);
  halted configurations are fixed: `stepD_of_halted`, `run_of_halted`.
* `HaltsWithin.mono`, `run_eq_of_haltsWithin` (after halting, the configuration is frozen),
  `run_eq_run_of_haltsWithin` (determinism: two halting times give the same final configuration).
* `time`: `time_eq_find`, `time_le_iff`, `time_eq_top_iff`, `time_eq_of_first`,
  `time_lt_top_iff`, `haltsWithin_time`.
* `accepts_iff_acceptsWithin` (`Accepts ↔ AcceptsWithin` at any `T ≥ time`),
  `acceptsWithin_mono`, `acceptsWithin_iff_of_le`.
* `timeD_le_iff`, `time_le_timeD`.
* `Decidable` instances for `Halted`, `HaltsWithin`, `AcceptsWithin`, and the Boolean clocked
  decision `decideWithin` with `decideWithin_eq_true_iff`.
-/

namespace MIPStar

namespace Machine

/-- One step, staying put on a halted configuration. -/
def stepD (P : Flat) (c : Cfg) : Cfg := (step P c).getD c

theorem run_eq_iterate (P : Flat) (t : ℕ) (c : Cfg) : run P t c = (stepD P)^[t] c := rfl

@[simp] theorem run_zero (P : Flat) (c : Cfg) : run P 0 c = c := rfl

/-- Unfolding `run` at the end. -/
theorem run_succ (P : Flat) (t : ℕ) (c : Cfg) : run P (t + 1) c = stepD P (run P t c) :=
  Function.iterate_succ_apply' _ _ _

/-- Unfolding `run` at the start. -/
theorem run_succ' (P : Flat) (t : ℕ) (c : Cfg) : run P (t + 1) c = run P t (stepD P c) :=
  Function.iterate_succ_apply _ _ _

/-- Composition of runs. -/
theorem run_add (P : Flat) (s t : ℕ) (c : Cfg) : run P (s + t) c = run P t (run P s c) := by
  rw [run_eq_iterate, add_comm, Function.iterate_add_apply]; rfl

/-- Halting is decided by the instruction under the program counter. -/
theorem halted_iff (P : Flat) (c : Cfg) :
    Halted P c ↔ P[c.pc]? = none ∨ P[c.pc]? = some .halt := by
  unfold Halted step
  rcases h : P[c.pc]? with _ | i
  · simp
  · cases i <;> simp

/-- Whether a configuration is halted depends only on its program counter. -/
theorem halted_iff_of_pc_eq (P : Flat) {c c' : Cfg} (h : c.pc = c'.pc) :
    Halted P c ↔ Halted P c' := by
  rw [halted_iff, halted_iff, h]

theorem stepD_of_halted {P : Flat} {c : Cfg} (h : Halted P c) : stepD P c = c := by
  unfold stepD; rw [show step P c = none from h]; rfl

theorem stepD_of_not_halted {P : Flat} {c : Cfg} (h : ¬Halted P c) :
    step P c = some (stepD P c) := by
  unfold stepD Halted at *
  cases hs : step P c with
  | none => exact absurd hs h
  | some c' => rfl

/-- Halted configurations are fixed by `run`. -/
theorem run_of_halted {P : Flat} {c : Cfg} (h : Halted P c) (t : ℕ) : run P t c = c :=
  Function.iterate_fixed (stepD_of_halted h) t

/-- After halting, the configuration does not change. -/
theorem run_eq_of_haltsWithin {P : Flat} {c : Cfg} {s t : ℕ} (h : HaltsWithin P c s)
    (hst : s ≤ t) : run P t c = run P s c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [run_add, run_of_halted h]

/-- `HaltsWithin` is monotone in the clock. -/
theorem HaltsWithin.mono {P : Flat} {c : Cfg} {s t : ℕ} (h : HaltsWithin P c s) (hst : s ≤ t) :
    HaltsWithin P c t := by
  unfold HaltsWithin; rw [run_eq_of_haltsWithin h hst]; exact h

/-- Determinism: two halting clocks give the same final configuration. -/
theorem run_eq_run_of_haltsWithin {P : Flat} {c : Cfg} {s t : ℕ} (hs : HaltsWithin P c s)
    (ht : HaltsWithin P c t) : run P s c = run P t c := by
  rcases le_total s t with h | h
  · exact (run_eq_of_haltsWithin hs h).symm
  · exact run_eq_of_haltsWithin ht h

/-- `HaltsWithin P c 0` means `c` itself is halted. -/
@[simp] theorem haltsWithin_zero {P : Flat} {c : Cfg} : HaltsWithin P c 0 ↔ Halted P c :=
  Iff.rfl

/-- Halting within `s + t` steps from `c` is halting within `t` from the configuration at `s`. -/
theorem haltsWithin_add {P : Flat} {c : Cfg} {s t : ℕ} :
    HaltsWithin P c (s + t) ↔ HaltsWithin P (run P s c) t := by
  unfold HaltsWithin; rw [run_add]

/-! ### Running time -/

open Classical in
/-- The running time is the first halting time, `⊤` if there is none. -/
theorem time_eq_find (P : Flat) (c : Cfg) :
    time P c = if h : ∃ t, HaltsWithin P c t then ((Nat.find h : ℕ) : ℕ∞) else ⊤ := by
  unfold time
  split_ifs with h
  · apply le_antisymm
    · exact iInf_le (fun t : {t // HaltsWithin P c t} => (t.1 : ℕ∞)) ⟨_, Nat.find_spec h⟩
    · exact le_iInf fun t => Nat.cast_le.2 (Nat.find_min' h t.2)
  · haveI : IsEmpty {t // HaltsWithin P c t} := ⟨fun t => h ⟨t.1, t.2⟩⟩
    exact iInf_of_empty _

/-- `time P c ≤ t` iff `P` halts within `t` steps. -/
theorem time_le_iff {P : Flat} {c : Cfg} {t : ℕ} : time P c ≤ t ↔ HaltsWithin P c t := by
  classical
  rw [time_eq_find]
  split_ifs with h
  · rw [Nat.cast_le, Nat.find_le_iff]
    exact ⟨fun ⟨m, hm, hh⟩ => hh.mono hm, fun ht => ⟨t, le_rfl, ht⟩⟩
  · simp only [top_le_iff, ENat.coe_ne_top, false_iff]
    exact fun ht => h ⟨t, ht⟩

/-- `time P c = ⊤` iff `P` never halts from `c`. -/
theorem time_eq_top_iff {P : Flat} {c : Cfg} : time P c = ⊤ ↔ ∀ t, ¬HaltsWithin P c t := by
  classical
  rw [time_eq_find]
  split_ifs with h
  · simp only [ENat.coe_ne_top, false_iff, not_forall, not_not]; exact h
  · simp only [true_iff]; exact fun t ht => h ⟨t, ht⟩

/-- `time P c < ⊤` iff `P` halts from `c`. -/
theorem time_lt_top_iff {P : Flat} {c : Cfg} : time P c < ⊤ ↔ ∃ t, HaltsWithin P c t := by
  rw [lt_top_iff_ne_top, Ne, time_eq_top_iff]; push_neg; rfl

/-- If `P` halts at `t` and not before, its running time is `t`. -/
theorem time_eq_of_first {P : Flat} {c : Cfg} {t : ℕ} (ht : HaltsWithin P c t)
    (hmin : ∀ s < t, ¬HaltsWithin P c s) : time P c = t := by
  classical
  have h : ∃ t, HaltsWithin P c t := ⟨t, ht⟩
  rw [time_eq_find, dif_pos h, Nat.cast_inj, Nat.find_eq_iff]
  exact ⟨ht, hmin⟩

/-- A halting run halts within its running time. -/
theorem haltsWithin_time {P : Flat} {c : Cfg} {t : ℕ} (ht : time P c = t) : HaltsWithin P c t :=
  time_le_iff.1 ht.le

/-! ### Acceptance -/

/-- Acceptance within `s` is preserved by more time. -/
theorem acceptsWithin_mono {P : Flat} {inp : List (List Bool)} {s t : ℕ}
    (h : AcceptsWithin P inp s) (hst : s ≤ t) : AcceptsWithin P inp t := by
  refine ⟨h.1.mono hst, ?_⟩
  unfold outputAt; rw [run_eq_of_haltsWithin h.1 hst]; exact h.2

/-- Once halted, acceptance does not depend on the clock. -/
theorem acceptsWithin_iff_of_haltsWithin {P : Flat} {inp : List (List Bool)} {s t : ℕ}
    (hs : HaltsWithin P (init inp) s) (ht : HaltsWithin P (init inp) t) :
    AcceptsWithin P inp s ↔ AcceptsWithin P inp t := by
  unfold AcceptsWithin outputAt
  rw [run_eq_run_of_haltsWithin hs ht]; simp [hs, ht]

/-- `Accepts` is `AcceptsWithin` at any clock at least the running time. -/
theorem accepts_iff_acceptsWithin {P : Flat} {inp : List (List Bool)} {T : ℕ}
    (hT : time P (init inp) ≤ T) : Accepts P inp ↔ AcceptsWithin P inp T := by
  have hT' := time_le_iff.1 hT
  exact ⟨fun ⟨s, hs⟩ => (acceptsWithin_iff_of_haltsWithin hs.1 hT').1 hs, fun h => ⟨T, h⟩⟩

/-- Accepting implies halting. -/
theorem Accepts.time_lt_top {P : Flat} {inp : List (List Bool)} (h : Accepts P inp) :
    time P (init inp) < ⊤ :=
  time_lt_top_iff.2 (h.elim fun T hT => ⟨T, hT.1⟩)

/-! ### Deciders -/

/-- Each running time is bounded by `timeD`. -/
theorem time_le_timeD (D : Flat) (n : ℕ) (x y a b : List Bool) :
    time D (init (decInput n x y a b)) ≤ timeD D n := by
  unfold timeD
  exact le_iSup_of_le x <| le_iSup_of_le y <| le_iSup_of_le a <| le_iSup_of_le b le_rfl

/-- `timeD D n ≤ T` iff `D` halts within `T` steps on every input of index `n`. -/
theorem timeD_le_iff {D : Flat} {n T : ℕ} :
    timeD D n ≤ T ↔ ∀ x y a b, HaltsWithin D (init (decInput n x y a b)) T := by
  unfold timeD
  simp only [iSup_le_iff, time_le_iff]

/-- For a decider with `timeD D n ≤ T`, deciding is accepting within `T`. -/
theorem decides_iff_acceptsWithin {D : Flat} {n T : ℕ} (hT : timeD D n ≤ T)
    (x y a b : List Bool) : decides D n x y a b ↔ AcceptsWithin D (decInput n x y a b) T :=
  accepts_iff_acceptsWithin ((time_le_timeD D n x y a b).trans hT)

/-! ### Decidability -/

instance (P : Flat) (c : Cfg) : Decidable (Halted P c) :=
  decidable_of_iff ((step P c).isNone = true) Option.isNone_iff_eq_none

instance (P : Flat) (c : Cfg) (t : ℕ) : Decidable (HaltsWithin P c t) :=
  inferInstanceAs (Decidable (Halted P (run P t c)))

instance (P : Flat) (inp : List (List Bool)) (t : ℕ) : Decidable (AcceptsWithin P inp t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The clocked Boolean decision of a decider: does `D` accept `(n, x, y, a, b)` within `T`
steps? -/
def decideWithin (D : Flat) (n : ℕ) (x y a b : List Bool) (T : ℕ) : Bool :=
  decide (AcceptsWithin D (decInput n x y a b) T)

theorem decideWithin_eq_true_iff {D : Flat} {n : ℕ} {x y a b : List Bool} {T : ℕ} :
    decideWithin D n x y a b T = true ↔ AcceptsWithin D (decInput n x y a b) T :=
  decide_eq_true_iff

/-- For a decider with `timeD D n ≤ T`, the clocked decision is the decision. -/
theorem decideWithin_eq_true_iff_decides {D : Flat} {n T : ℕ} (hT : timeD D n ≤ T)
    {x y a b : List Bool} : decideWithin D n x y a b T = true ↔ decides D n x y a b := by
  rw [decideWithin_eq_true_iff, decides_iff_acceptsWithin hT]

end Machine

end MIPStar
