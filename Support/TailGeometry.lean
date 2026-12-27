import Support.Tail
import Support.ImproveTables

/-! Instantiate the two tests on actual Boolean tables. -/
noncomputable section
open Sec4.Characters Sec5.Tables
namespace RankTail
variable {α : Type} {P : Finset α} {m : ℕ}

def addF (a : Table (V m) P) (x : α) (p : Pair m) :=
  Sign.errors (Improve.row a x) p.1 p.2

def diffF (a b : Table (V m) P) (x : α) (p : Pair m) :=
  Sign.miss (Improve.row a x p.1) (Improve.row b x p.1)

theorem addF_bounds (a : Table (V m) P) (x : α) (p : Pair m) :
    0 ≤ addF a x p ∧ addF a x p ≤ 1 := by
  unfold addF Sign.errors
  split <;> norm_num

theorem diffF_bounds (a b : Table (V m) P) (x : α) (p : Pair m) :
    0 ≤ diffF a b x p ∧ diffF a b x p ≤ 1 := by
  unfold diffF Sign.miss
  split <;> norm_num

end RankTail
