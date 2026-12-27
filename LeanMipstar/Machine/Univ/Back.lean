import LeanMipstar.Machine.Compile
import LeanMipstar.Machine.Basic

/-!
# Converse simulation: a halting compiled program comes from a terminating execution

`Machine/Compile.lean` proves that every execution `Prog.Exec p σ σ' t` is simulated by the
compiled flat code. Here we prove the converse needed for halting arguments: if the flat code of
`p`, started at its first instruction, ever leaves the address range of the code of `p`, then
`p` has an execution (`Univ.exec_of_exit`). Since the compiled code contains no `halt`
instruction, a halting run of `compile p` must leave that range, so `compile p` halts on `σ`
iff `p` terminates on `σ` (`Univ.exists_exec_iff_halts`).
-/

namespace MIPStar

namespace Machine

namespace Univ

open Prog

/-- The compiled code contains no `halt` instruction. -/
theorem halt_not_mem_compileAt : ∀ (p : Prog) (off : ℕ), Instr.halt ∉ compileAt off p
  | .skip, _ => by simp [compileAt]
  | .push _ _, _ => by simp [compileAt]
  | .pop _, _ => by simp [compileAt]
  | .seq p q, off => by
    simp only [compileAt, List.mem_append, not_or]
    exact ⟨halt_not_mem_compileAt p _, halt_not_mem_compileAt q _⟩
  | .case r a b c, off => by
    simp only [compileAt, List.mem_append, List.mem_singleton, not_or, jmp, reduceCtorEq,
      not_false_eq_true, true_and, and_true]
    exact ⟨⟨halt_not_mem_compileAt a _, halt_not_mem_compileAt b _⟩,
      halt_not_mem_compileAt c _⟩
  | .loop r b, off => by
    simp only [compileAt, List.mem_append, List.mem_singleton, not_or, jmp, reduceCtorEq,
      not_false_eq_true, true_and, and_true]
    exact halt_not_mem_compileAt b _

/-- A configuration whose program counter lies inside halt-free code is not halted. -/
theorem not_halted_of_codeAt {P : Flat} {off : ℕ} {code : List Instr} (hc : CodeAt P off code)
    (hh : Instr.halt ∉ code) {c : Cfg} (h1 : off ≤ c.pc) (h2 : c.pc < off + code.length) :
    ¬ Halted P c := by
  have := hc (c.pc - off) (by omega)
  rw [show off + (c.pc - off) = c.pc by omega] at this
  rw [halted_iff, this]
  rintro (h | h)
  · simp at h
  · simp only [Option.some.injEq] at h
    exact hh (h ▸ List.getElem_mem _)

/-- Split a run at an intermediate time. -/
theorem run_split (P : Flat) {s k : ℕ} (c : Cfg) (hk : k ≤ s) :
    run P s c = run P (s - k) (run P k c) := by
  rw [← run_add, Nat.add_sub_cancel' hk]

/-- **Converse simulation.** If the code of `p` sits at `off` in `P` and the run of `P` from
`⟨off, σ⟩` is outside the address range `[off, off + p.codeLen)` at time `s`, then `p`
terminates from `σ` within `s` steps. -/
theorem exec_of_exit (p : Prog) : ∀ {P : Flat} {off : ℕ}, CodeAt P off (compileAt off p) →
    ∀ (s : ℕ) (σ : Store), ¬ (off ≤ (run P s ⟨off, σ⟩).pc ∧
      (run P s ⟨off, σ⟩).pc < off + p.codeLen) → ∃ σ' t, t ≤ s ∧ Exec p σ σ' t := by
  induction p with
  | skip => intro P off _ s σ _; exact ⟨σ, 0, by omega, .skip σ⟩
  | push r b =>
    intro P off _ s σ hs
    rcases s with _ | s
    · exact absurd ⟨le_rfl, by simp [codeLen]⟩ hs
    · exact ⟨_, 1, by omega, .push r b σ⟩
  | pop r =>
    intro P off _ s σ hs
    rcases s with _ | s
    · exact absurd ⟨le_rfl, by simp [codeLen]⟩ hs
    · exact ⟨_, 1, by omega, .pop r σ⟩
  | seq p q ihp ihq =>
    intro P off hc s σ hs
    simp only [compileAt] at hc
    obtain ⟨h1, h2⟩ := codeAt_append.mp hc
    rw [length_compileAt] at h2
    obtain ⟨σ₁, t₁, ht₁, e₁⟩ := ihp h1 s σ (fun h => hs ⟨h.1, by simp [codeLen]; omega⟩)
    have r1 := (e₁.flatSteps h1).run_eq
    rw [run_split P _ ht₁, r1] at hs
    obtain ⟨σ₂, t₂, ht₂, e₂⟩ := ihq h2 (s - t₁) σ₁
      (fun h => hs ⟨by omega, by simp [codeLen]; omega⟩)
    exact ⟨σ₂, t₁ + t₂, by omega, e₁.seq e₂⟩
  | case r a b c iha ihb ihc =>
    intro P off hc s σ hs
    simp only [compileAt, List.append_assoc] at hc
    obtain ⟨h0, hc⟩ := codeAt_append.mp hc
    obtain ⟨ha, hc⟩ := codeAt_append.mp hc
    obtain ⟨hj1, hc⟩ := codeAt_append.mp hc
    obtain ⟨hb, hc⟩ := codeAt_append.mp hc
    obtain ⟨hj2, hc⟩ := codeAt_append.mp hc
    obtain ⟨hcc, hj3⟩ := codeAt_append.mp hc
    simp only [List.length_singleton, length_compileAt] at ha hj1 hb hj2 hcc
    have hb' : CodeAt P (off + a.codeLen + 2) (compileAt (off + a.codeLen + 2) b) := by
      convert hb using 1; omega
    have hc' : CodeAt P (off + a.codeLen + b.codeLen + 3)
        (compileAt (off + a.codeLen + b.codeLen + 3) c) := by
      convert hcc using 1; omega
    have h0' := codeAt_singleton.mp h0
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · exact absurd ⟨le_rfl, by simp [codeLen]⟩ hs
      · exact h
    rw [run_split P _ hs1] at hs
    rcases hr : σ r with _ | ⟨_ | _, l⟩
    · rw [(fsteps_branch_nil h0' hr).run_eq] at hs
      obtain ⟨σ', t, ht, e⟩ := iha ha (s - 1) σ
        (fun h => hs ⟨by omega, by simp [codeLen]; omega⟩)
      have r1 := (e.flatSteps ha).run_eq
      have ht' : t + 1 ≤ s - 1 := by
        by_contra hlt
        have : s - 1 = t := by omega
        rw [this, r1] at hs; exact hs ⟨by simp; omega, by simp [codeLen]; omega⟩
      exact ⟨σ', t + 2, by omega, .caseNil hr e⟩
    · rw [(fsteps_branch_false h0' hr).run_eq] at hs
      obtain ⟨σ', t, ht, e⟩ := ihb hb' (s - 1) σ
        (fun h => hs ⟨by omega, by simp [codeLen]; omega⟩)
      have r1 := (e.flatSteps hb').run_eq
      have ht' : t + 1 ≤ s - 1 := by
        by_contra hlt
        have : s - 1 = t := by omega
        rw [this, r1] at hs; exact hs ⟨by simp; omega, by simp [codeLen]; omega⟩
      exact ⟨σ', t + 2, by omega, .caseF hr e⟩
    · rw [(fsteps_branch_true h0' hr).run_eq] at hs
      obtain ⟨σ', t, ht, e⟩ := ihc hc' (s - 1) σ
        (fun h => hs ⟨by omega, by simp [codeLen]; omega⟩)
      have r1 := (e.flatSteps hc').run_eq
      have ht' : t + 1 ≤ s - 1 := by
        by_contra hlt
        have : s - 1 = t := by omega
        rw [this, r1] at hs; exact hs ⟨by simp; omega, by simp [codeLen]; omega⟩
      exact ⟨σ', t + 2, by omega, .caseT hr e⟩
  | loop r body ih =>
    intro P off hc s
    have hc0 := hc
    simp only [compileAt, List.append_assoc] at hc
    obtain ⟨h0, hc⟩ := codeAt_append.mp hc
    obtain ⟨hb, hj⟩ := codeAt_append.mp hc
    simp only [List.length_singleton, length_compileAt] at hb hj
    have h0' := codeAt_singleton.mp h0
    have hj' : P[off + 1 + body.codeLen]? = some (jmp off) := by
      simpa using codeAt_singleton.mp hj
    induction s using Nat.strong_induction_on with
    | _ s ihs =>
      intro σ hs
      have hs1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with rfl | h
        · exact absurd ⟨le_rfl, by simp [codeLen]⟩ hs
        · exact h
      by_cases hr : σ r = []
      · exact ⟨σ, 1, hs1, .loopDone hr⟩
      obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil hr
      have s0 : FSteps P ⟨off, σ⟩ 1 ⟨off + 1, σ⟩ := by
        cases x
        · exact fsteps_branch_false h0' hx
        · exact fsteps_branch_true h0' hx
      have hs' := hs
      rw [run_split P _ hs1, s0.run_eq] at hs'
      obtain ⟨σ₁, t₁, ht₁, e₁⟩ := ih hb (s - 1) σ
        (fun h => hs' ⟨by omega, by simp [codeLen]; omega⟩)
      have r1 := (e₁.flatSteps hb).run_eq
      have ht' : t₁ + 1 ≤ s - 1 := by
        by_contra hlt
        have : s - 1 = t₁ := by omega
        rw [this, r1] at hs'; exact hs' ⟨by simp; omega, by simp [codeLen]; omega⟩
      rw [run_split P _ (show t₁ ≤ s - 1 by omega), r1,
        run_split P _ (show 1 ≤ s - 1 - t₁ by omega), (fsteps_jmp σ₁ hj').run_eq] at hs'
      obtain ⟨σ₂, t₂, ht₂, e₂⟩ := ihs (s - 1 - t₁ - 1) (by omega) σ₁ hs'
      exact ⟨σ₂, t₁ + t₂ + 2, by omega, .loopStep hr e₁ e₂⟩

/-- `compile p` halts from `σ` (at some time) iff `p` terminates from `σ`. -/
theorem exists_exec_iff_halts (p : Prog) (σ : Store) :
    (∃ σ' t, Exec p σ σ' t) ↔ ∃ n, HaltsWithin (compile p) ⟨0, σ⟩ n := by
  have hc : CodeAt (compile p) 0 (compileAt 0 p) := by
    simpa using codeAt_middle [] (compileAt 0 p) [.halt]
  constructor
  · rintro ⟨σ', t, e⟩; exact ⟨t, e.haltsWithin_compile⟩
  · rintro ⟨n, hn⟩
    obtain ⟨σ', t, -, e⟩ := exec_of_exit p hc n σ (fun h =>
      not_halted_of_codeAt hc (halt_not_mem_compileAt p 0) h.1
        (by rw [length_compileAt]; exact h.2) hn)
    exact ⟨σ', t, e⟩

end Univ

end Machine

end MIPStar
