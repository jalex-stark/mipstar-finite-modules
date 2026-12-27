import FiniteModules.Efficient
import FiniteModules.Unconditional

/-! The main theorems, with their statements written out. -/

open MIPStar MIPStar.Machine MIPStar.Language FiniteModules
open Nat.Partrec (Code)

/-- A computable map from programs to finite games. If the program halts on 0, some
finite-dimensional strategy wins with probability 1. Otherwise the quantum value is at
most 1/2. -/
theorem halting_reduction : ∃ f : Code → CGame, Computable f ∧ ∀ c : Code,
    ((c.eval 0).Dom → ∃ (d e : ℕ) (S : Strategy (f c) d e), (f c).toGame.winProb S.corr = 1) ∧
    (¬(c.eval 0).Dom → (f c).qValue ≤ 1 / 2) :=
  stageB_perfect

/-- One polynomial-time two-prover one-round verifier for the halting problem, reading the
program in binary. -/
theorem efficient_verifier : ∃ V : Protocol, ∀ c : Code,
    ((c.eval 0).Dom → ∃ (d e : ℕ) (S : Strategy (V.game (Nat.bits (Encodable.encode c))) d e),
      (V.game (Nat.bits (Encodable.encode c))).toGame.winProb S.corr = 1) ∧
    (¬(c.eval 0).Dom → (V.game (Nat.bits (Encodable.encode c))).qValue ≤ 1 / 2) :=
  Poly.halting_verifier

/-- MIP* = RE for two provers and one round. -/
theorem mipstar_eq_re (L : List Bool → Prop) :
    (∃ V : Protocol, ∀ z, (L z → (V.game z).qValue = 1) ∧ (¬L z → (V.game z).qValue ≤ 1 / 2)) ↔
      REPred L :=
  Poly.mipstar_eq_re L

/-- info: 'halting_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms halting_reduction
/-- info: 'efficient_verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms efficient_verifier
/-- info: 'mipstar_eq_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mipstar_eq_re
