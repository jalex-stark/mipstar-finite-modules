import LeanMipstar.Machine.Prog

/-!
# Compiling structured programs to flat programs

`Prog.compileAt off p` emits the flat code of `p` placed at absolute address `off`; on
termination it falls through to `off + p.codeLen`. `Prog.compile p = compileAt 0 p ++ [halt]`.

Layout (with `jmp L := branch 0 L L L`):
* `case r a b c` at `off`: `branch r A B C`, code of `a`, `jmp E`, code of `b`, `jmp E`,
  code of `c`, `jmp E` (every branch costs exactly `2 +` its body).
* `loop r body` at `off`: `branch r E (off+1) (off+1)`, code of `body`, `jmp off`.

Main theorem (`Prog.Exec.flatSteps`, exact step count): if `Exec p σ σ' t` and the code of `p`
sits at `off` inside `P`, then `P` goes from `⟨off, σ⟩` to `⟨off + p.codeLen, σ'⟩` in exactly
`t` steps, without halting in between. Corollaries for `compile p`: `run`, `HaltsWithin`,
`time = t` exactly, and the output; size bound `(compile p).length ≤ 4 * p.size + 1`; register
and jump-target bounds.
-/

namespace MIPStar

namespace Machine

namespace Prog

/-- Unconditional jump. -/
def jmp (L : ℕ) : Instr := .branch 0 L L L

/-- Flat code of `p` placed at absolute address `off`. -/
def compileAt (off : ℕ) : Prog → List Instr
  | skip => []
  | push r b => [.push r b]
  | pop r => [.pop r]
  | seq p q => compileAt off p ++ compileAt (off + p.codeLen) q
  | case r a b c =>
    let E := off + a.codeLen + b.codeLen + c.codeLen + 4
    [.branch r (off + 1) (off + a.codeLen + 2) (off + a.codeLen + b.codeLen + 3)] ++
      compileAt (off + 1) a ++ [jmp E] ++ compileAt (off + a.codeLen + 2) b ++ [jmp E] ++
      compileAt (off + a.codeLen + b.codeLen + 3) c ++ [jmp E]
  | loop r body =>
    [.branch r (off + body.codeLen + 2) (off + 1) (off + 1)] ++ compileAt (off + 1) body ++
      [jmp off]

/-- The flat program of `p`: its code at address `0`, then `halt`. -/
def compile (p : Prog) : Flat := compileAt 0 p ++ [.halt]

@[simp] theorem length_compileAt (off : ℕ) (p : Prog) : (compileAt off p).length = p.codeLen := by
  induction p generalizing off with
  | skip => rfl
  | push => rfl
  | pop => rfl
  | seq p q ihp ihq => simp [compileAt, codeLen, ihp, ihq]
  | case r a b c iha ihb ihc => simp [compileAt, codeLen, iha, ihb, ihc]; omega
  | loop r b ih => simp [compileAt, codeLen, ih]

/-- `code` is found in `P` starting at address `off`. -/
def CodeAt (P : Flat) (off : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), P[off + i]? = some code[i]

theorem codeAt_append {P : Flat} {off : ℕ} {a b : List Instr} :
    CodeAt P off (a ++ b) ↔ CodeAt P off a ∧ CodeAt P (off + a.length) b := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega); rw [this, List.getElem_append_left]
    · have := h (a.length + i) (by simp; omega)
      rw [← Nat.add_assoc] at this; rw [this, List.getElem_append_right (by omega)]
      simp
  · rintro ⟨ha, hb⟩ i hi
    by_cases h : i < a.length
    · rw [ha i h, List.getElem_append_left h]
    · have := hb (i - a.length) (by simp at hi; omega)
      rw [show off + a.length + (i - a.length) = off + i by omega] at this
      rw [this, List.getElem_append_right (by omega)]

theorem codeAt_singleton {P : Flat} {off : ℕ} {x : Instr} :
    CodeAt P off [x] ↔ P[off]? = some x := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi; simpa using h

/-- The code placed between `pre` and `post` is at address `pre.length`. -/
theorem codeAt_middle (pre code post : List Instr) :
    CodeAt (pre ++ code ++ post) pre.length code := by
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    show pre.length + i - pre.length = i by omega, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi]

/-- Flat execution without halting: `FSteps P c t c'` means that `t` steps lead from `c` to
`c'`, each step being an actual (non-halting) step. -/
inductive FSteps (P : Flat) : Cfg → ℕ → Cfg → Prop
  | refl (c : Cfg) : FSteps P c 0 c
  | tick {c c₁ c' : Cfg} {t : ℕ} :
      Machine.step P c = some c₁ → FSteps P c₁ t c' → FSteps P c (t + 1) c'

theorem FSteps.trans {P : Flat} {c c₁ c₂ : Cfg} {s t : ℕ} (h₁ : FSteps P c s c₁)
    (h₂ : FSteps P c₁ t c₂) : FSteps P c (s + t) c₂ := by
  induction h₁ with
  | refl => simpa using h₂
  | tick h _ ih =>
    rw [Nat.add_right_comm]; exact .tick h (ih h₂)

theorem FSteps.single {P : Flat} {c c' : Cfg} (h : Machine.step P c = some c') : FSteps P c 1 c' :=
  .tick h (.refl _)

/-- `FSteps` computes `run`. -/
theorem FSteps.run_eq {P : Flat} {c c' : Cfg} {t : ℕ} (h : FSteps P c t c') :
    run P t c = c' := by
  induction h with
  | refl => rfl
  | tick h _ ih =>
    rw [run, Function.iterate_succ_apply]; simp only [h, Option.getD_some]; exact ih

/-- No configuration strictly before the end of an `FSteps` run is halted. -/
theorem FSteps.not_halted {P : Flat} {c c' : Cfg} {t : ℕ} (h : FSteps P c t c') :
    ∀ s < t, ¬ Halted P (run P s c) := by
  induction h with
  | refl => intro s hs; omega
  | @tick c c₁ c' t hc _ ih =>
    intro s hs
    cases s with
    | zero => simp [run, Halted, hc]
    | succ s =>
      rw [run, Function.iterate_succ_apply]; simp only [hc, Option.getD_some]
      exact ih s (by omega)

theorem fsteps_push {P : Flat} {pc : ℕ} {r : ℕ} {b : Bool} (σ : Store)
    (h : P[pc]? = some (.push r b)) :
    FSteps P ⟨pc, σ⟩ 1 ⟨pc + 1, Function.update σ r (b :: σ r)⟩ :=
  .single (by simp [Machine.step, h])

theorem fsteps_pop {P : Flat} {pc : ℕ} {r : ℕ} (σ : Store) (h : P[pc]? = some (.pop r)) :
    FSteps P ⟨pc, σ⟩ 1 ⟨pc + 1, Function.update σ r (σ r).tail⟩ :=
  .single (by simp [Machine.step, h])

theorem fsteps_jmp {P : Flat} {pc L : ℕ} (σ : Store) (h : P[pc]? = some (jmp L)) :
    FSteps P ⟨pc, σ⟩ 1 ⟨L, σ⟩ :=
  .single (by
    simp only [Machine.step, h, jmp]
    rcases σ 0 with _ | ⟨_ | _, _⟩ <;> rfl)

theorem fsteps_branch_nil {P : Flat} {pc r a b c : ℕ} {σ : Store}
    (h : P[pc]? = some (.branch r a b c)) (hr : σ r = []) : FSteps P ⟨pc, σ⟩ 1 ⟨a, σ⟩ :=
  .single (by simp [Machine.step, h, hr])

theorem fsteps_branch_false {P : Flat} {pc r a b c : ℕ} {σ : Store} {l : List Bool}
    (h : P[pc]? = some (.branch r a b c)) (hr : σ r = false :: l) :
    FSteps P ⟨pc, σ⟩ 1 ⟨b, σ⟩ :=
  .single (by simp [Machine.step, h, hr])

theorem fsteps_branch_true {P : Flat} {pc r a b c : ℕ} {σ : Store} {l : List Bool}
    (h : P[pc]? = some (.branch r a b c)) (hr : σ r = true :: l) :
    FSteps P ⟨pc, σ⟩ 1 ⟨c, σ⟩ :=
  .single (by simp [Machine.step, h, hr])

theorem FSteps.congr_start {P : Flat} {pc pc' : ℕ} {σ : Store} {t : ℕ} {c : Cfg}
    (h : FSteps P ⟨pc, σ⟩ t c) (hpc : pc = pc') : FSteps P ⟨pc', σ⟩ t c := hpc ▸ h

theorem FSteps.congr {P : Flat} {c c' c'' : Cfg} {t t' : ℕ} (h : FSteps P c t c')
    (ht : t = t') (hc : c' = c'') : FSteps P c t' c'' := ht ▸ hc ▸ h

/-- **Simulation theorem** (exact step count). -/
theorem Exec.flatSteps {p : Prog} {σ σ' : Store} {t : ℕ} (h : Exec p σ σ' t) {P : Flat}
    {off : ℕ} (hc : CodeAt P off (compileAt off p)) :
    FSteps P ⟨off, σ⟩ t ⟨off + p.codeLen, σ'⟩ := by
  induction h generalizing off with
  | skip σ => simpa [codeLen] using FSteps.refl (P := P) ⟨off, σ⟩
  | push r b σ =>
    exact fsteps_push σ (by simpa using codeAt_singleton.mp hc)
  | pop r σ =>
    exact fsteps_pop σ (by simpa using codeAt_singleton.mp hc)
  | @seq p q σ σ₁ σ₂ t₁ t₂ _ _ ih₁ ih₂ =>
    simp only [compileAt] at hc
    obtain ⟨h1, h2⟩ := codeAt_append.mp hc
    rw [length_compileAt] at h2
    exact ((ih₁ h1).trans (ih₂ h2)).congr rfl (by simp [codeLen, Nat.add_assoc])
  | @caseNil r a b c σ σ' t hr _ ih =>
    simp only [compileAt, List.append_assoc] at hc
    obtain ⟨h0, hc⟩ := codeAt_append.mp hc
    obtain ⟨ha, hc⟩ := codeAt_append.mp hc
    obtain ⟨hj, -⟩ := codeAt_append.mp hc
    simp only [List.length_singleton, length_compileAt] at ha hj
    have s0 := fsteps_branch_nil (codeAt_singleton.mp h0) hr
    have s2 := fsteps_jmp σ' (by simpa using codeAt_singleton.mp hj)
    exact ((s0.trans (ih ha)).trans (s2.congr_start (by omega))).congr (by omega)
      (by simp [codeLen]; omega)
  | @caseF r a b c σ σ' t l hr _ ih =>
    simp only [compileAt, List.append_assoc] at hc
    obtain ⟨h0, hc⟩ := codeAt_append.mp hc
    obtain ⟨-, hc⟩ := codeAt_append.mp hc
    obtain ⟨-, hc⟩ := codeAt_append.mp hc
    obtain ⟨hb, hc⟩ := codeAt_append.mp hc
    obtain ⟨hj, -⟩ := codeAt_append.mp hc
    simp only [List.length_singleton, length_compileAt] at hb hj
    have s0 := fsteps_branch_false (codeAt_singleton.mp h0) hr
    have s2 := fsteps_jmp σ' (by simpa using codeAt_singleton.mp hj)
    have hb' : CodeAt P (off + a.codeLen + 2) (compileAt (off + a.codeLen + 2) b) := by
      convert hb using 1; omega
    exact ((s0.trans (ih hb')).trans (s2.congr_start (by omega))).congr (by omega)
      (by simp [codeLen]; omega)
  | @caseT r a b c σ σ' t l hr _ ih =>
    simp only [compileAt, List.append_assoc] at hc
    obtain ⟨h0, hc⟩ := codeAt_append.mp hc
    obtain ⟨-, hc⟩ := codeAt_append.mp hc
    obtain ⟨-, hc⟩ := codeAt_append.mp hc
    obtain ⟨-, hc⟩ := codeAt_append.mp hc
    obtain ⟨-, hc⟩ := codeAt_append.mp hc
    obtain ⟨hcc, hj⟩ := codeAt_append.mp hc
    simp only [List.length_singleton, length_compileAt] at hcc hj
    have s0 := fsteps_branch_true (codeAt_singleton.mp h0) hr
    have s2 := fsteps_jmp σ' (by simpa using codeAt_singleton.mp hj)
    have hc' : CodeAt P (off + a.codeLen + b.codeLen + 3)
        (compileAt (off + a.codeLen + b.codeLen + 3) c) := by
      convert hcc using 1; omega
    exact ((s0.trans (ih hc')).trans (s2.congr_start (by omega))).congr (by omega)
      (by simp [codeLen]; omega)
  | @loopDone r body σ hr =>
    simp only [compileAt, List.append_assoc] at hc
    obtain ⟨h0, -⟩ := codeAt_append.mp hc
    have s0 := fsteps_branch_nil (codeAt_singleton.mp h0) hr
    exact s0.congr rfl (by simp [codeLen]; omega)
  | @loopStep r body σ σ₁ σ₂ t₁ t₂ hr _ _ ih₁ ih₂ =>
    have hc0 := hc
    simp only [compileAt, List.append_assoc] at hc
    obtain ⟨h0, hc⟩ := codeAt_append.mp hc
    obtain ⟨hb, hj⟩ := codeAt_append.mp hc
    simp only [List.length_singleton, length_compileAt] at hb hj
    obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil hr
    have s0' : FSteps P ⟨off, σ⟩ 1 ⟨off + 1, σ⟩ := by
      cases x
      · exact fsteps_branch_false (codeAt_singleton.mp h0) hx
      · exact fsteps_branch_true (codeAt_singleton.mp h0) hx
    have s2 := fsteps_jmp σ₁ (by simpa using codeAt_singleton.mp hj)
    have s3 := ih₂ hc0
    exact (((s0'.trans (ih₁ hb)).trans (s2.congr_start (by omega))).trans s3).congr (by omega) rfl

/-- Simulation theorem in the `pre ++ code ++ post` form, stated with `run`, with the exact
number of steps, and with no halting strictly before. -/
theorem Exec.run_embedded {p : Prog} {σ σ' : Store} {t : ℕ} (h : Exec p σ σ' t)
    (pre post : List Instr) :
    run (pre ++ compileAt pre.length p ++ post) t ⟨pre.length, σ⟩ =
        ⟨pre.length + (compileAt pre.length p).length, σ'⟩ ∧
      ∀ s < t, ¬ Halted (pre ++ compileAt pre.length p ++ post) (run (pre ++ compileAt
        pre.length p ++ post) s ⟨pre.length, σ⟩) := by
  have := h.flatSteps (codeAt_middle pre (compileAt pre.length p) post)
  rw [length_compileAt]
  exact ⟨this.run_eq, this.not_halted⟩

theorem compile_getElem_codeLen (p : Prog) : (compile p)[p.codeLen]? = some .halt := by
  simp [compile]

/-- `compile p` from `⟨0, σ⟩`: after exactly `t` steps it is at the final `halt`. -/
theorem Exec.run_compile {p : Prog} {σ σ' : Store} {t : ℕ} (h : Exec p σ σ' t) :
    run (compile p) t ⟨0, σ⟩ = ⟨p.codeLen, σ'⟩ := by
  have := h.flatSteps (P := compile p) (off := 0) (by
    have := codeAt_middle [] (compileAt 0 p) [.halt]; simpa using this)
  simpa using this.run_eq

theorem Exec.haltsWithin_compile {p : Prog} {σ σ' : Store} {t : ℕ} (h : Exec p σ σ' t) :
    HaltsWithin (compile p) ⟨0, σ⟩ t := by
  simp [HaltsWithin, h.run_compile, Halted, step, compile_getElem_codeLen]

/-- The running time of `compile p` is exactly the cost `t`. -/
theorem Exec.time_compile {p : Prog} {σ σ' : Store} {t : ℕ} (h : Exec p σ σ' t) :
    time (compile p) ⟨0, σ⟩ = t := by
  have hn := (h.flatSteps (P := compile p) (off := 0) (by
    have := codeAt_middle [] (compileAt 0 p) [.halt]; simpa using this)).not_halted
  apply le_antisymm
  · exact iInf_le_of_le ⟨t, h.haltsWithin_compile⟩ le_rfl
  · refine le_iInf fun s => ?_
    have : t ≤ s.1 := by
      by_contra hlt; exact hn s.1 (by omega) s.2
    exact_mod_cast this

/-- The output of `compile p` on inputs `inp` is register `0` of the final store. -/
theorem Exec.outputAt_compile {p : Prog} {inp : List (List Bool)} {σ' : Store} {t : ℕ}
    (h : Exec p (init inp).st σ' t) : outputAt (compile p) inp t = σ' 0 := by
  have := h.run_compile
  simp only [outputAt]
  exact congrArg (fun c => Cfg.st c 0) this

/-- Acceptance of `compile p` within the cost. -/
theorem Exec.acceptsWithin_compile {p : Prog} {inp : List (List Bool)} {σ' : Store} {t : ℕ}
    (h : Exec p (init inp).st σ' t) (h0 : σ' 0 = [true]) :
    AcceptsWithin (compile p) inp t :=
  ⟨h.haltsWithin_compile, by rw [h.outputAt_compile, h0]⟩

theorem codeLen_le_size (p : Prog) : p.codeLen ≤ 4 * p.size := by
  induction p with
  | skip => simp [codeLen]
  | push => simp [codeLen, size]
  | pop => simp [codeLen, size]
  | seq p q ihp ihq => simp only [codeLen, size]; omega
  | case r a b c iha ihb ihc => simp only [codeLen, size]; omega
  | loop r b ih => simp only [codeLen, size]; omega

/-- Size bound. -/
theorem length_compile_le (p : Prog) : (compile p).length ≤ 4 * p.size + 1 := by
  simp [compile]; exact codeLen_le_size p

/-- An instruction with registers at most `R` and jump targets at most `L`. -/
def InstrBounded (R L : ℕ) : Instr → Prop
  | .push r _ => r ≤ R
  | .pop r => r ≤ R
  | .branch r a b c => r ≤ R ∧ a ≤ L ∧ b ≤ L ∧ c ≤ L
  | .halt => True

theorem compileAt_bounded (p : Prog) (off : ℕ) :
    ∀ x ∈ compileAt off p, InstrBounded p.maxReg (off + p.codeLen) x := by
  induction p generalizing off with
  | skip => simp [compileAt]
  | push r b => simp [compileAt, InstrBounded, maxReg]
  | pop r => simp [compileAt, InstrBounded, maxReg]
  | seq p q ihp ihq =>
    intro x hx
    simp only [compileAt, List.mem_append] at hx
    rcases hx with hx | hx
    · have := ihp off x hx
      cases x <;> simp only [InstrBounded, maxReg, codeLen] at this ⊢ <;> omega
    · have := ihq _ x hx
      cases x <;> simp only [InstrBounded, maxReg, codeLen] at this ⊢ <;> omega
  | case r a b c iha ihb ihc =>
    intro x hx
    simp only [compileAt, List.mem_append, List.mem_singleton] at hx
    rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
    · subst hx; simp only [InstrBounded, maxReg, codeLen]; omega
    · have := iha _ x hx
      cases x <;> simp only [InstrBounded, maxReg, codeLen] at this ⊢ <;> omega
    · subst hx; simp only [InstrBounded, jmp, maxReg, codeLen]; omega
    · have := ihb _ x hx
      cases x <;> simp only [InstrBounded, maxReg, codeLen] at this ⊢ <;> omega
    · subst hx; simp only [InstrBounded, jmp, maxReg, codeLen]; omega
    · have := ihc _ x hx
      cases x <;> simp only [InstrBounded, maxReg, codeLen] at this ⊢ <;> omega
    · subst hx; simp only [InstrBounded, jmp, maxReg, codeLen]; omega
  | loop r b ih =>
    intro x hx
    simp only [compileAt, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · subst hx; simp only [InstrBounded, maxReg, codeLen]; omega
    · have := ih _ x hx
      cases x <;> simp only [InstrBounded, maxReg, codeLen] at this ⊢ <;> omega
    · subst hx; simp only [InstrBounded, jmp, maxReg, codeLen]; omega

/-- Every instruction of `compile p` uses registers `≤ p.maxReg` and jumps to addresses
`≤ p.codeLen` (the address of the final `halt`). -/
theorem compile_bounded (p : Prog) :
    ∀ x ∈ compile p, InstrBounded p.maxReg p.codeLen x := by
  intro x hx
  simp only [compile, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · simpa using compileAt_bounded p 0 x hx
  · trivial

end Prog

end Machine

end MIPStar
