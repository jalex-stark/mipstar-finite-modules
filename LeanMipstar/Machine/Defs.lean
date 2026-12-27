import Mathlib

/-!
# The machine model: flat register programs over bit strings

The paper (Section 3.1) models samplers and deciders as Turing machines. Turing machines do not
appear in the statement of the final theorem; they are scaffolding inside the proof. This project
uses instead the following model, chosen so that (a) programs are easy to write and to bound,
(b) a step is a local update, so that a tableau-style Cook–Levin theorem can be proved for it,
and (c) programs are finite data, so that a program can receive and run another program.

* A *store* assigns a bit string (`List Bool`) to each register `r : ℕ`. A register is used as a
  stack: the head of the list is the top.
* A *flat program* is a list of instructions: push a bit, pop, a three-way branch on the top of a
  register (empty / `false` / `true`), and halt.
* A *configuration* is a program counter and a store. Time is the number of steps.

Conventions for machines with inputs: the `i`-th input (0-based) is the initial content of
register `i`, all other registers are empty, the program counter starts at `0`, and the output is
the content of register `0` when the machine halts. A machine *accepts* if it halts with output
`[true]`. Natural numbers are passed in binary, least significant bit first (`Nat.bits`).

This file is part of the trusted base of the machine layer: it contains only definitions.
-/

namespace MIPStar

namespace Machine

/-- The contents of all registers. -/
abbrev Store := ℕ → List Bool

/-- Instructions of a flat program. -/
inductive Instr
  /-- Prepend the bit `b` to register `r`. -/
  | push (r : ℕ) (b : Bool)
  /-- Remove the head of register `r` (no effect if it is empty). -/
  | pop (r : ℕ)
  /-- Jump to `lNil`, `lF` or `lT` according to whether register `r` is empty, has head `false`,
  or has head `true`. The store is unchanged. -/
  | branch (r : ℕ) (lNil lF lT : ℕ)
  /-- Stop. -/
  | halt
  deriving DecidableEq, Repr

/-- A flat program. A program counter beyond the end of the list also means "stop". -/
abbrev Flat := List Instr

/-- A configuration: program counter and store. -/
structure Cfg where
  /-- The program counter. -/
  pc : ℕ
  /-- The store. -/
  st : Store

/-- One step of the program `P`; `none` exactly when the configuration is halted (the program
counter is out of range or points at `halt`). -/
def step (P : Flat) (c : Cfg) : Option Cfg :=
  match P[c.pc]? with
  | none => none
  | some .halt => none
  | some (.push r b) => some ⟨c.pc + 1, Function.update c.st r (b :: c.st r)⟩
  | some (.pop r) => some ⟨c.pc + 1, Function.update c.st r (c.st r).tail⟩
  | some (.branch r lNil lF lT) =>
    some ⟨match c.st r with
      | [] => lNil
      | false :: _ => lF
      | true :: _ => lT, c.st⟩

/-- A configuration is halted when no step is possible. -/
def Halted (P : Flat) (c : Cfg) : Prop := step P c = none

/-- The configuration after `t` steps; a halted configuration stays where it is. -/
def run (P : Flat) (t : ℕ) (c : Cfg) : Cfg := (fun c => (step P c).getD c)^[t] c

/-- `P`, started from `c`, is halted after at most `t` steps. -/
def HaltsWithin (P : Flat) (c : Cfg) (t : ℕ) : Prop := Halted P (run P t c)

/-- The running time of `P` from `c`: the least `t` with `HaltsWithin P c t`, and `⊤` if `P`
never halts (the paper's `TIME_{M,x}`). -/
noncomputable def time (P : Flat) (c : Cfg) : ℕ∞ :=
  ⨅ t : {t : ℕ // HaltsWithin P c t}, (t.1 : ℕ∞)

/-- The initial configuration on the given inputs: input `i` in register `i`. -/
def init (inp : List (List Bool)) : Cfg := ⟨0, fun r => inp.getD r []⟩

/-- The output of `P` on `inp` after `t` steps: the content of register `0`. -/
def outputAt (P : Flat) (inp : List (List Bool)) (t : ℕ) : List Bool := (run P t (init inp)).st 0

/-- `P` halts on `inp` within `T` steps with output `[true]`. -/
def AcceptsWithin (P : Flat) (inp : List (List Bool)) (T : ℕ) : Prop :=
  HaltsWithin P (init inp) T ∧ outputAt P inp T = [true]

/-- `P` halts on `inp` with output `[true]` (the paper's "halts and accepts"). -/
def Accepts (P : Flat) (inp : List (List Bool)) : Prop := ∃ T, AcceptsWithin P inp T

/-- The input tuple of a decider (`\label{def:decider}`): index `n` in binary, questions `x`, `y`,
answers `a`, `b`. -/
def decInput (n : ℕ) (x y a b : List Bool) : List (List Bool) := [Nat.bits n, x, y, a, b]

/-- The paper's `TIME_D(n)` for a program used as a decider: the supremum of the running time
over all questions and answers of every length, `⊤` if the program fails to halt on some input
of index `n`. -/
noncomputable def timeD (D : Flat) (n : ℕ) : ℕ∞ :=
  ⨆ (x : List Bool) (y : List Bool) (a : List Bool) (b : List Bool),
    time D (init (decInput n x y a b))

/-- The decision predicate of a program used as a decider: `1` iff it halts and accepts
(`\label{def:normal-game}`). -/
def decides (D : Flat) (n : ℕ) (x y a b : List Bool) : Prop := Accepts D (decInput n x y a b)

end Machine

end MIPStar
