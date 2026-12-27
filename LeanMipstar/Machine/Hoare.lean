import LeanMipstar.Machine.Compile

/-!
# A specification logic with cost for structured programs

The workhorse is the *functional* judgement

  `Prog.Runs p σ σ' n`  :=  `∃ t ≤ n, Exec p σ σ' t`

("`p` runs from `σ` to `σ'` within `n` steps"). Because execution is deterministic
(`Prog.Exec.det`) the final store is a function of the initial one, and in practice one writes
it as an explicit Lean term (a chain of `Function.update`s). Proofs then go *forward*:
`Runs.seq` composes, the case and loop rules unfold one step, and `runs_forBits` handles the
common "consume a register bit by bit" loop in one go. Relational pre/post-conditions are
available through `Prog.Spec` (derived from `Runs`) when the final store is not convenient to
write down.

Transfer to flat machines: `Runs.haltsWithin_compile`, `Runs.time_compile_le`,
`Runs.run_compile`, `Runs.outputAt_compile`, `Runs.acceptsWithin_compile`.

## How to write and verify a program

1. Write the program as a Lean function of its register arguments (and scratch registers,
   see the convention in `Machine/Lib0.lean`), e.g.
   `def dup (r s t : ℕ) : Prog := copy r s t ;; copy r s t`.
2. State its behaviour as a `Runs` lemma with an explicit final store and an explicit cost:
   ```
   theorem runs_dup (hd : [r, s, t].Nodup) (σ : Store) (ht : σ t = []) :
       Runs (dup r s t) σ (Function.update σ s (σ r ++ σ r ++ σ s))
         (26 * (σ r).length + 4)
   ```
3. Prove it forward: `refine ((runs_copy ...).seq (runs_copy ...)).of_eq ?_ ?_` where the two
   side goals are the store equation (`funext x; simp [Function.update_apply]; split_ifs ...`)
   and the cost inequality (`omega`/`nlinarith`). The worked example in `Lib0.lean`
   (`Prog.dup`, `Prog.runs_dup`) does exactly this.
4. Loops: if the loop eats a register bit by bit, build it with `forBits` and use
   `runs_forBits` (you only supply what one bit does); compute the closed form of
   `forBitsFun` by an induction on the list, with no programs involved. For other loops use
   `Runs.loopStep`/`Runs.loopDone` inside an induction, or the potential rule `Runs.loop_pot`.
5. Instantiate routines written on fixed registers elsewhere with `Runs.rename`.
-/

namespace MIPStar

namespace Machine

namespace Prog

open Function

/-- `p` runs from `σ` to `σ'` within `n` steps. -/
def Runs (p : Prog) (σ σ' : Store) (n : ℕ) : Prop := ∃ t ≤ n, Exec p σ σ' t

theorem Exec.runs {p : Prog} {σ σ' : Store} {t : ℕ} (h : Exec p σ σ' t) : Runs p σ σ' t :=
  ⟨t, le_rfl, h⟩

theorem Runs.mono {p : Prog} {σ σ' : Store} {n m : ℕ} (h : Runs p σ σ' n) (hnm : n ≤ m) :
    Runs p σ σ' m := let ⟨t, ht, e⟩ := h; ⟨t, ht.trans hnm, e⟩

/-- Rewrite the final store and weaken the bound at once. -/
theorem Runs.of_eq {p : Prog} {σ σ' σ'' : Store} {n m : ℕ} (h : Runs p σ σ' n)
    (hσ : σ' = σ'') (hnm : n ≤ m) : Runs p σ σ'' m := hσ ▸ h.mono hnm

/-- Final stores are unique. -/
theorem Runs.det {p : Prog} {σ σ₁ σ₂ : Store} {n m : ℕ} (h₁ : Runs p σ σ₁ n)
    (h₂ : Runs p σ σ₂ m) : σ₁ = σ₂ :=
  let ⟨_, _, e₁⟩ := h₁; let ⟨_, _, e₂⟩ := h₂; (e₁.det e₂).1

theorem runs_skip (σ : Store) : Runs skip σ σ 0 := (Exec.skip σ).runs

theorem runs_push (r : ℕ) (b : Bool) (σ : Store) :
    Runs (push r b) σ (update σ r (b :: σ r)) 1 := (Exec.push r b σ).runs

theorem runs_pop (r : ℕ) (σ : Store) : Runs (pop r) σ (update σ r (σ r).tail) 1 :=
  (Exec.pop r σ).runs

theorem Runs.seq {p q : Prog} {σ σ₁ σ₂ : Store} {n m : ℕ} (h₁ : Runs p σ σ₁ n)
    (h₂ : Runs q σ₁ σ₂ m) : Runs (p ;; q) σ σ₂ (n + m) :=
  let ⟨t₁, ht₁, e₁⟩ := h₁; let ⟨t₂, ht₂, e₂⟩ := h₂; ⟨_, by omega, e₁.seq e₂⟩

theorem Runs.caseNil {r : ℕ} {a b c : Prog} {σ σ' : Store} {n : ℕ} (hr : σ r = [])
    (h : Runs a σ σ' n) : Runs (case r a b c) σ σ' (n + 2) :=
  let ⟨t, ht, e⟩ := h; ⟨_, by omega, .caseNil hr e⟩

theorem Runs.caseF {r : ℕ} {a b c : Prog} {σ σ' : Store} {n : ℕ} {l : List Bool}
    (hr : σ r = false :: l) (h : Runs b σ σ' n) : Runs (case r a b c) σ σ' (n + 2) :=
  let ⟨t, ht, e⟩ := h; ⟨_, by omega, .caseF hr e⟩

theorem Runs.caseT {r : ℕ} {a b c : Prog} {σ σ' : Store} {n : ℕ} {l : List Bool}
    (hr : σ r = true :: l) (h : Runs c σ σ' n) : Runs (case r a b c) σ σ' (n + 2) :=
  let ⟨t, ht, e⟩ := h; ⟨_, by omega, .caseT hr e⟩

/-- Case on a nonempty register with head `x`, uniform in `x`. -/
theorem Runs.caseCons {r : ℕ} {a b c : Prog} {σ σ' : Store} {n : ℕ} {x : Bool}
    {l : List Bool} (hr : σ r = x :: l) (h : Runs (cond x c b) σ σ' n) :
    Runs (case r a b c) σ σ' (n + 2) := by
  cases x
  · exact Runs.caseF hr h
  · exact Runs.caseT hr h

theorem Runs.loopDone {r : ℕ} {body : Prog} {σ : Store} (hr : σ r = []) :
    Runs (loop r body) σ σ 1 := (Exec.loopDone hr).runs

theorem Runs.loopStep {r : ℕ} {body : Prog} {σ σ₁ σ₂ : Store} {n m : ℕ} (hr : σ r ≠ [])
    (h₁ : Runs body σ σ₁ n) (h₂ : Runs (loop r body) σ₁ σ₂ m) :
    Runs (loop r body) σ σ₂ (n + m + 2) :=
  let ⟨t₁, ht₁, e₁⟩ := h₁; let ⟨t₂, ht₂, e₂⟩ := h₂; ⟨_, by omega, .loopStep hr e₁ e₂⟩

/-- Loop rule with an invariant `I` and a potential `Φ`: if each iteration from an
invariant store with `r` nonempty costs `n` and lowers the potential by at least `n + 2`,
then the loop terminates, in a store satisfying `I` with `r` empty, within `Φ σ + 1` steps.
(The potential is both the variant and the amortised cost.) -/
theorem Runs.loop_pot {r : ℕ} {body : Prog} (I : Store → Prop) (Φ : Store → ℕ)
    (hstep : ∀ σ, I σ → σ r ≠ [] →
      ∃ σ' n, Runs body σ σ' n ∧ I σ' ∧ Φ σ' + n + 2 ≤ Φ σ) :
    ∀ σ, I σ → ∃ σ', I σ' ∧ σ' r = [] ∧ Runs (loop r body) σ σ' (Φ σ + 1) := by
  intro σ
  induction hk : Φ σ using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
    intro hI
    by_cases hr : σ r = []
    · exact ⟨σ, hI, hr, (Runs.loopDone hr).mono (by omega)⟩
    · obtain ⟨σ₁, n, h₁, hI₁, hΦ⟩ := hstep σ hI hr
      obtain ⟨σ₂, hI₂, hr₂, h₂⟩ := ih (Φ σ₁) (by omega) σ₁ rfl hI₁
      exact ⟨σ₂, hI₂, hr₂, (Runs.loopStep hr h₁ h₂).mono (by omega)⟩

/-- Loop rule with a variant `V` and a uniform per-iteration cost `c`. -/
theorem Runs.loop_var {r : ℕ} {body : Prog} (I : Store → Prop) (V : Store → ℕ) (c : ℕ)
    (hstep : ∀ σ, I σ → σ r ≠ [] → ∃ σ', Runs body σ σ' c ∧ I σ' ∧ V σ' < V σ) :
    ∀ σ, I σ → ∃ σ', I σ' ∧ σ' r = [] ∧ Runs (loop r body) σ σ' (V σ * (c + 2) + 1) :=
  Runs.loop_pot I (fun σ => V σ * (c + 2)) fun σ hI hr => by
    obtain ⟨σ', h, hI', hV⟩ := hstep σ hI hr
    refine ⟨σ', c, h, hI', ?_⟩
    have : (V σ' + 1) * (c + 2) ≤ V σ * (c + 2) := Nat.mul_le_mul_right _ hV
    simp only [add_mul, one_mul] at this
    show V σ' * (c + 2) + c + 2 ≤ V σ * (c + 2); omega

/-- Registers outside `p.writes` are unchanged. -/
theorem Runs.writes_eq {p : Prog} {σ σ' : Store} {n : ℕ} (h : Runs p σ σ' n) {r : ℕ}
    (hr : r ∉ p.writes) : σ' r = σ r := let ⟨_, _, e⟩ := h; e.writes_eq hr

/-- Frame rule. -/
theorem Runs.frame {p : Prog} {σ σ' τ : Store} {n : ℕ} (h : Runs p σ σ' n)
    (hτ : ∀ r ∈ p.regs, τ r = σ r) : Runs p τ (mergeOn p.regs σ' τ) n :=
  let ⟨_, ht, e⟩ := h; ⟨_, ht, e.frame hτ⟩

/-- Renaming rule: a routine verified on registers `0, 1, 2, …` can be run on registers
`f 0, f 1, f 2, …`. -/
theorem Runs.rename {f : ℕ → ℕ} (hf : Injective f) {p : Prog} {σ' τ : Store} {n : ℕ}
    (h : Runs p (τ ∘ f) σ' n) : Runs (p.rename f) τ (extend f σ' τ) n :=
  let ⟨_, ht, e⟩ := h; ⟨_, ht, e.rename hf rfl⟩

/-! ### Transfer to flat programs -/

theorem run_of_halted' {P : Flat} {c : Cfg} (h : Halted P c) (k : ℕ) : run P k c = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, iterate_succ_apply]; unfold Halted at h; simp only [h, Option.getD_none]; exact ih

theorem Runs.run_compile {p : Prog} {σ σ' : Store} {n : ℕ} (h : Runs p σ σ' n) :
    run (compile p) n ⟨0, σ⟩ = ⟨p.codeLen, σ'⟩ := by
  obtain ⟨t, ht, e⟩ := h
  have hh := e.haltsWithin_compile
  rw [show n = (n - t) + t by omega, run, iterate_add_apply, ← run, ← run,
    run_of_halted' hh, e.run_compile]

theorem Runs.haltsWithin_compile {p : Prog} {σ σ' : Store} {n : ℕ} (h : Runs p σ σ' n) :
    HaltsWithin (compile p) ⟨0, σ⟩ n := by
  simp [HaltsWithin, h.run_compile, Halted, Machine.step, compile_getElem_codeLen]

theorem Runs.time_compile_le {p : Prog} {σ σ' : Store} {n : ℕ} (h : Runs p σ σ' n) :
    time (compile p) ⟨0, σ⟩ ≤ n := by
  obtain ⟨t, ht, e⟩ := h
  rw [e.time_compile]; exact_mod_cast ht

theorem Runs.outputAt_compile {p : Prog} {inp : List (List Bool)} {σ' : Store} {n : ℕ}
    (h : Runs p (init inp).st σ' n) : outputAt (compile p) inp n = σ' 0 := by
  have := h.run_compile
  simp only [outputAt]
  exact congrArg (fun c => Cfg.st c 0) this

theorem Runs.acceptsWithin_compile {p : Prog} {inp : List (List Bool)} {σ' : Store} {n : ℕ}
    (h : Runs p (init inp).st σ' n) (h0 : σ' 0 = [true]) :
    AcceptsWithin (compile p) inp n :=
  ⟨h.haltsWithin_compile, by rw [h.outputAt_compile, h0]⟩

/-! ### Relational specifications -/

/-- Relational specification with cost: from every store satisfying `pre`, `p` terminates in
a store related to the initial one by `post`, within `cost σ` steps. -/
def Spec (p : Prog) (pre : Store → Prop) (post : Store → Store → Prop) (cost : Store → ℕ) :
    Prop :=
  ∀ σ, pre σ → ∃ σ', post σ σ' ∧ Runs p σ σ' (cost σ)

theorem Spec.of_runs {p : Prog} {pre : Store → Prop} {f : Store → Store} {cost : Store → ℕ}
    (h : ∀ σ, pre σ → Runs p σ (f σ) (cost σ)) :
    Spec p pre (fun σ σ' => σ' = f σ) cost := fun σ hσ => ⟨f σ, rfl, h σ hσ⟩

theorem Spec.conseq {p : Prog} {pre pre' : Store → Prop} {post post' : Store → Store → Prop}
    {cost cost' : Store → ℕ} (h : Spec p pre post cost) (hpre : ∀ σ, pre' σ → pre σ)
    (hpost : ∀ σ σ', pre' σ → post σ σ' → post' σ σ')
    (hcost : ∀ σ, pre' σ → cost σ ≤ cost' σ) : Spec p pre' post' cost' := fun σ hσ =>
  let ⟨σ', h₁, h₂⟩ := h σ (hpre σ hσ); ⟨σ', hpost σ σ' hσ h₁, h₂.mono (hcost σ hσ)⟩

/-- Sequencing: the second program's precondition must follow from the first's postcondition,
and its cost is bounded by `cost₂'` in terms of the initial store. -/
theorem Spec.seq {p q : Prog} {pre : Store → Prop} {post₁ : Store → Store → Prop}
    {pre₂ : Store → Prop} {post₂ : Store → Store → Prop} {cost₁ cost₂ cost₂' : Store → ℕ}
    (h₁ : Spec p pre post₁ cost₁) (h₂ : Spec q pre₂ post₂ cost₂)
    (hmid : ∀ σ σ₁, pre σ → post₁ σ σ₁ → pre₂ σ₁ ∧ cost₂ σ₁ ≤ cost₂' σ) :
    Spec (p ;; q) pre (fun σ σ₂ => ∃ σ₁, post₁ σ σ₁ ∧ post₂ σ₁ σ₂)
      (fun σ => cost₁ σ + cost₂' σ) := fun σ hσ => by
  obtain ⟨σ₁, hp₁, r₁⟩ := h₁ σ hσ
  obtain ⟨hpre₂, hc⟩ := hmid σ σ₁ hσ hp₁
  obtain ⟨σ₂, hp₂, r₂⟩ := h₂ σ₁ hpre₂
  exact ⟨σ₂, ⟨σ₁, hp₁, hp₂⟩, r₁.seq (r₂.mono hc)⟩

/-- Loop rule for `Spec`: invariant `I` (relating the initial store to the current one) and a
potential `Φ`. -/
theorem Spec.loop {r : ℕ} {body : Prog} {pre : Store → Prop} (I : Store → Store → Prop)
    (Φ : Store → ℕ) (hinit : ∀ σ, pre σ → I σ σ)
    (hstep : ∀ σ₀ σ, I σ₀ σ → σ r ≠ [] →
      ∃ σ' n, Runs body σ σ' n ∧ I σ₀ σ' ∧ Φ σ' + n + 2 ≤ Φ σ) :
    Spec (loop r body) pre (fun σ₀ σ => I σ₀ σ ∧ σ r = []) (fun σ => Φ σ + 1) := by
  intro σ₀ hσ₀
  obtain ⟨σ', h1, h2, h3⟩ := Runs.loop_pot (I σ₀) Φ (hstep σ₀) σ₀ (hinit σ₀ hσ₀)
  exact ⟨σ', ⟨h1, h2⟩, h3⟩

/-! ### Bitwise loops -/

/-- Consume register `x` bit by bit: pop the head, then run `pF` or `pT` according to it. -/
def forBits (x : ℕ) (pF pT : Prog) : Prog := loop x (case x skip (pop x ;; pF) (pop x ;; pT))

/-- The store computed by `forBits x pF pT` when `pF`, `pT` compute `gF`, `gT`. -/
def forBitsFun (x : ℕ) (gF gT : Store → Store) : List Bool → Store → Store
  | [], τ => update τ x []
  | b :: bs, τ => forBitsFun x gF gT bs ((cond b gT gF) (update τ x bs))

/-- The bitwise loop rule. `pF`, `pT` must compute `gF`, `gT` within `cF`, `cT` steps and
not change register `x`. -/
theorem runs_forBits {x : ℕ} {pF pT : Prog} {gF gT : Store → Store} {cF cT : ℕ}
    (hF : ∀ τ, Runs pF τ (gF τ) cF) (hT : ∀ τ, Runs pT τ (gT τ) cT)
    (hFx : ∀ τ, gF τ x = τ x) (hTx : ∀ τ, gT τ x = τ x) (σ : Store) :
    Runs (forBits x pF pT) σ (forBitsFun x gF gT (σ x) σ)
      ((σ x).length * (max cF cT + 5) + 1) := by
  generalize hxs : σ x = xs
  induction xs generalizing σ with
  | nil =>
    simp only [forBitsFun, List.length_nil, zero_mul, zero_add]
    rw [← hxs, update_eq_self]; exact Runs.loopDone hxs
  | cons b bs ih =>
    have hpop : update σ x (σ x).tail = update σ x bs := by rw [hxs]; rfl
    have hb : Runs (cond b (pop x ;; pT) (pop x ;; pF)) σ (cond b gT gF (update σ x bs))
        (max cF cT + 1) := by
      cases b
      · exact ((runs_pop x σ).seq (hF _)).of_eq (by rw [hpop]; rfl) (by omega)
      · exact ((runs_pop x σ).seq (hT _)).of_eq (by rw [hpop]; rfl) (by omega)
    have hx' : cond b gT gF (update σ x bs) x = bs := by
      cases b <;> simp [hFx, hTx]
    have := Runs.loopStep (by rw [hxs]; simp) (Runs.caseCons hxs hb) (ih _ hx')
    refine this.mono ?_
    simp only [List.length_cons, add_mul, one_mul]; omega

end Prog

end Machine

end MIPStar
