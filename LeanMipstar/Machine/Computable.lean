import LeanMipstar.Machine.Basic
import LeanMipstar.Machine.Encode

/-!
# Bounded execution is computable

Stores are represented as finite data `FStore := List (List Bool)`: register `r` holds
`l.getD r []` (`toStore`), so the representation of an input tuple is the tuple itself
(`init inp = toCfg (0, inp)`). Writing register `r` extends the list with empty registers up to
index `r` (`setReg`).

API (namespace `MIPStar.Machine`):

* `FStore`, `toStore`, `setReg`, `toStore_setReg`; `FCfg := ℕ × FStore`, `toCfg`, `init_eq_toCfg`.
* `stepFin`, `runFin` (executable), with the simulation theorems `step_toCfg`, `stepD_toCfg`,
  `run_toCfg`.
* Bridges: `haltsWithin_init_iff`, `outputAt_eq_runFin`.
* Primitive recursiveness (`Primrec`, hence `Computable`), jointly in program, inputs and clock:
  `stepFin_primrec`, `runFin_primrec`, `haltsWithin_primrec`, `outputAt_primrec`,
  `acceptsWithin_primrec`, and the `Computable` versions `haltsWithin_computable`,
  `outputAt_computable`, `acceptsWithin_computable`.
-/

namespace MIPStar

namespace Machine

/-- Finite stores: register `r` holds the `r`-th entry (empty past the end). -/
abbrev FStore := List (List Bool)

/-- Finite configurations: program counter and finite store. -/
abbrev FCfg := ℕ × FStore

/-- The store represented by a finite store. -/
def toStore (l : FStore) : Store := fun r => l.getD r []

/-- The configuration represented by a finite configuration. -/
def toCfg (c : FCfg) : Cfg := ⟨c.1, toStore c.2⟩

theorem init_eq_toCfg (inp : List (List Bool)) : init inp = toCfg (0, inp) := rfl

/-- Write `v` into register `r` of a finite store (padding with empty registers). -/
def setReg (l : FStore) (r : ℕ) (v : List Bool) : FStore :=
  (List.range (max l.length (r + 1))).map fun i => if i = r then v else l.getD i []

theorem toStore_setReg (l : FStore) (r : ℕ) (v : List Bool) :
    toStore (setReg l r v) = Function.update (toStore l) r v := by
  funext q
  simp only [toStore, setReg, Function.update_apply]
  by_cases hq : q < max l.length (r + 1)
  · rw [List.getD_eq_getElem _ _ (by simpa using hq)]
    simp only [List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simpa using hq)]
    have h1 : q ≠ r := by omega
    rw [if_neg h1, List.getD_eq_default _ _ (by omega)]

/-- The branch target for a register with content `v`. -/
def branchTarget (v : List Bool) (lNil lF lT : ℕ) : ℕ :=
  match v.head? with
  | none => lNil
  | some b => bif b then lT else lF

theorem branchTarget_eq (v : List Bool) (lNil lF lT : ℕ) :
    branchTarget v lNil lF lT = (match v with | [] => lNil | false :: _ => lF | true :: _ => lT)
    := by
  rcases v with _ | ⟨_ | _, _⟩ <;> rfl

/-- One step of an instruction on a finite configuration. -/
def stepInstrFin (c : FCfg) : Instr → Option FCfg
  | .push r b => some (c.1 + 1, setReg c.2 r (b :: c.2.getD r []))
  | .pop r => some (c.1 + 1, setReg c.2 r (c.2.getD r []).tail)
  | .branch r lNil lF lT => some (branchTarget (c.2.getD r []) lNil lF lT, c.2)
  | .halt => none

/-- One step of `P` on a finite configuration. -/
def stepFin (P : Flat) (c : FCfg) : Option FCfg := P[c.1]?.bind (stepInstrFin c)

/-- `t` steps of `P` on a finite configuration. -/
def runFin (P : Flat) (t : ℕ) (c : FCfg) : FCfg := (fun c => (stepFin P c).getD c)^[t] c

/-- Simulation of one step. -/
theorem step_toCfg (P : Flat) (c : FCfg) : step P (toCfg c) = (stepFin P c).map toCfg := by
  obtain ⟨pc, l⟩ := c
  unfold step stepFin
  simp only [toCfg]
  rcases P[pc]? with _ | i
  · rfl
  · cases i with
    | halt => rfl
    | push r b => simp [stepInstrFin, toCfg, toStore_setReg]; rfl
    | pop r => simp [stepInstrFin, toCfg, toStore_setReg]; rfl
    | branch r lNil lF lT =>
      simp only [stepInstrFin, Option.bind_some, Option.map_some, toCfg, branchTarget_eq]
      rfl

theorem stepD_toCfg (P : Flat) (c : FCfg) :
    stepD P (toCfg c) = toCfg ((stepFin P c).getD c) := by
  unfold stepD; rw [step_toCfg]; cases stepFin P c <;> rfl

/-- Simulation of runs. -/
theorem run_toCfg (P : Flat) (t : ℕ) (c : FCfg) : run P t (toCfg c) = toCfg (runFin P t c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih, stepD_toCfg, runFin, runFin, Function.iterate_succ_apply']

theorem halted_toCfg_iff (P : Flat) (c : FCfg) : Halted P (toCfg c) ↔ stepFin P c = none := by
  unfold Halted; rw [step_toCfg, Option.map_eq_none_iff]

/-- Halting within `t`, computed on finite configurations. -/
theorem haltsWithin_init_iff (P : Flat) (inp : List (List Bool)) (t : ℕ) :
    HaltsWithin P (init inp) t ↔ (stepFin P (runFin P t (0, inp))).isSome = false := by
  unfold HaltsWithin
  rw [init_eq_toCfg, run_toCfg, halted_toCfg_iff, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none]

/-- The output after `t` steps, computed on finite configurations. -/
theorem outputAt_eq_runFin (P : Flat) (inp : List (List Bool)) (t : ℕ) :
    outputAt P inp t = (runFin P t (0, inp)).2.getD 0 [] := by
  unfold outputAt; rw [init_eq_toCfg, run_toCfg]; rfl

/-! ### Primitive recursiveness -/

section Primrec

open Primrec

theorem setReg_primrec : Primrec fun p : FStore × ℕ × List Bool => setReg p.1 p.2.1 p.2.2 := by
  have hg : Primrec₂ fun (p : FStore × ℕ × List Bool) (i : ℕ) =>
      if i = p.2.1 then p.2.2 else p.1.getD i [] :=
    (Primrec.ite (Primrec.eq.comp snd (fst.comp (snd.comp fst))) (snd.comp (snd.comp fst))
      ((list_getD []).comp (fst.comp fst) snd)).to₂
  exact (list_map (list_range.comp (nat_max.comp (list_length.comp fst)
    (succ.comp (fst.comp snd)))) hg).of_eq fun _ => rfl

theorem branchTarget_primrec :
    Primrec fun p : List Bool × ℕ × ℕ × ℕ => branchTarget p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h : Primrec₂ fun (p : List Bool × ℕ × ℕ × ℕ) (b : Bool) =>
      bif b then p.2.2.2 else p.2.2.1 :=
    (Primrec.cond snd (snd.comp (snd.comp (snd.comp fst)))
      (fst.comp (snd.comp (snd.comp fst)))).to₂
  exact (option_casesOn (list_head?.comp fst) (fst.comp snd) h).of_eq fun p => by
    unfold branchTarget; cases p.1.head? <;> rfl

theorem stepInstrFin_primrec : Primrec₂ stepInstrFin := by
  -- work on `α := FCfg × Instr`, through `instrEquiv`
  let α := FCfg × Instr
  have hc : Primrec fun a : α => a.1 := fst
  have hreg : ∀ {f : α × ℕ → ℕ}, Primrec f → Primrec fun q : α × ℕ => q.1.1.2.getD (f q) [] :=
    fun hf => (list_getD []).comp (snd.comp (fst.comp fst)) hf
  have hpush : Primrec₂ fun (a : α) (s : ℕ × Bool) =>
      (some (a.1.1 + 1, setReg a.1.2 s.1 (s.2 :: a.1.2.getD s.1 [])) : Option FCfg) := by
    refine (option_some.comp ((succ.comp (fst.comp (fst.comp fst))).pair
      (setReg_primrec.comp ((snd.comp (fst.comp fst)).pair ((fst.comp snd).pair
        (list_cons.comp (snd.comp snd) ((list_getD []).comp (snd.comp (fst.comp fst))
          (fst.comp snd)))))))).to₂
  have hpop : Primrec₂ fun (a : α) (r : ℕ) =>
      (some (a.1.1 + 1, setReg a.1.2 r (a.1.2.getD r []).tail) : Option FCfg) :=
    (option_some.comp ((succ.comp (fst.comp (fst.comp fst))).pair
      (setReg_primrec.comp ((snd.comp (fst.comp fst)).pair (snd.pair
        (list_tail.comp (hreg snd))))))).to₂
  have hbr : Primrec₂ fun (a : α) (s : ℕ × ℕ × ℕ × ℕ) =>
      (some (branchTarget (a.1.2.getD s.1 []) s.2.1 s.2.2.1 s.2.2.2, a.1.2) : Option FCfg) :=
    (option_some.comp ((branchTarget_primrec.comp
      (((list_getD []).comp (snd.comp (fst.comp fst)) (fst.comp snd)).pair
      (snd.comp snd))).pair (snd.comp (fst.comp fst)))).to₂
  have hhalt : Primrec₂ fun (_ : α) (_ : Unit) => (none : Option FCfg) := (const none).to₂
  have hin3 : Primrec₂ fun (a : α) (s : (ℕ × ℕ × ℕ × ℕ) ⊕ Unit) =>
      (Sum.casesOn s (fun s => some (branchTarget (a.1.2.getD s.1 []) s.2.1 s.2.2.1 s.2.2.2,
        a.1.2)) (fun _ => none) : Option FCfg) :=
    (sumCasesOn snd (hbr.comp₂ (fst.comp₂ .left) .right)
      (hhalt.comp₂ (fst.comp₂ .left) .right)).to₂
  have hin2 : Primrec₂ fun (a : α) (s : ℕ ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕ Unit) =>
      (Sum.casesOn s (fun r => some (a.1.1 + 1, setReg a.1.2 r (a.1.2.getD r []).tail))
        (fun s => Sum.casesOn s (fun s => some (branchTarget (a.1.2.getD s.1 []) s.2.1 s.2.2.1
          s.2.2.2, a.1.2)) (fun _ => none)) : Option FCfg) :=
    (sumCasesOn snd (hpop.comp₂ (fst.comp₂ .left) .right)
      (hin3.comp₂ (fst.comp₂ .left) .right)).to₂
  have hall : Primrec fun a : α =>
      (Sum.casesOn (instrEquiv a.2)
        (fun s => some (a.1.1 + 1, setReg a.1.2 s.1 (s.2 :: a.1.2.getD s.1 [])))
        (fun s => Sum.casesOn s (fun r => some (a.1.1 + 1, setReg a.1.2 r (a.1.2.getD r []).tail))
          (fun s => Sum.casesOn s (fun s => some (branchTarget (a.1.2.getD s.1 []) s.2.1 s.2.2.1
            s.2.2.2, a.1.2)) (fun _ => none))) : Option FCfg) :=
    sumCasesOn ((Primrec.of_equiv (e := instrEquiv)).comp snd) hpush hin2
  exact hall.of_eq fun ⟨c, i⟩ => by cases i <;> rfl

theorem stepFin_primrec : Primrec₂ stepFin :=
  (option_bind (list_getElem?.comp fst (fst.comp snd))
    (stepInstrFin_primrec.comp₂ (snd.comp₂ .left) .right)).of_eq fun _ => rfl

/-- `runFin` is primitive recursive, jointly in the program, the clock and the configuration. -/
theorem runFin_primrec : Primrec fun p : Flat × ℕ × FCfg => runFin p.1 p.2.1 p.2.2 :=
  (nat_iterate (fst.comp snd) (snd.comp snd)
    ((option_getD.comp (stepFin_primrec.comp (fst.comp fst) snd) snd).to₂)).of_eq
    fun _ => rfl

private theorem runFin_init_primrec :
    Primrec fun p : Flat × List (List Bool) × ℕ => runFin p.1 p.2.2 (0, p.2.1) :=
  runFin_primrec.comp (fst.pair ((snd.comp snd).pair ((const 0).pair (fst.comp snd))))

/-- Halting within the clock is primitive recursive (as a Boolean function). -/
theorem haltsWithin_primrec :
    Primrec fun p : Flat × List (List Bool) × ℕ => decide (HaltsWithin p.1 (init p.2.1) p.2.2) :=
  (Primrec.not.comp (option_isSome.comp (stepFin_primrec.comp fst runFin_init_primrec))).of_eq
    fun p => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, haltsWithin_init_iff]; simp

/-- The output after `t` steps is primitive recursive. -/
theorem outputAt_primrec :
    Primrec fun p : Flat × List (List Bool) × ℕ => outputAt p.1 p.2.1 p.2.2 :=
  ((list_getD []).comp (snd.comp runFin_init_primrec) (const 0)).of_eq fun _ =>
    (outputAt_eq_runFin _ _ _).symm

/-- Acceptance within the clock is primitive recursive (as a Boolean function). -/
theorem acceptsWithin_primrec :
    Primrec fun p : Flat × List (List Bool) × ℕ => decide (AcceptsWithin p.1 p.2.1 p.2.2) :=
  (Primrec.and.comp haltsWithin_primrec
    (Primrec.eq.comp outputAt_primrec (const [true])).decide).of_eq fun _ => by
    unfold AcceptsWithin; simp

end Primrec

/-- Halting within the clock is computable, jointly in program, inputs and clock. -/
theorem haltsWithin_computable :
    Computable fun p : Flat × List (List Bool) × ℕ => decide (HaltsWithin p.1 (init p.2.1) p.2.2)
    := haltsWithin_primrec.to_comp

/-- The output after `t` steps is computable, jointly in program, inputs and clock. -/
theorem outputAt_computable :
    Computable fun p : Flat × List (List Bool) × ℕ => outputAt p.1 p.2.1 p.2.2 :=
  outputAt_primrec.to_comp

/-- Acceptance within the clock is computable, jointly in program, inputs and clock. -/
theorem acceptsWithin_computable :
    Computable fun p : Flat × List (List Bool) × ℕ => decide (AcceptsWithin p.1 p.2.1 p.2.2) :=
  acceptsWithin_primrec.to_comp

end Machine

end MIPStar
