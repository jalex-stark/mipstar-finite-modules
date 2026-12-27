import LeanMipstar.Tables.Alphabet
import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Game.Basic
import LeanMipstar.Statement

/-!
# Explicit game tables for `def:normal-game`

The constructor takes the two sampling maps on bit strings and a Boolean decider. Each seed
contributes one unit of mass. In particular collisions between different seeds are retained.
No real numbers, field operations, or choices of finite-type enumerations occur in the code.
-/

namespace MIPStar.Tables

/-- Question coordinates of a seed, as natural numbers in `def:sampler-sample`. -/
def sample (s : ℕ) (L R : List Bool → List Bool) (z : List Bool) : ℕ × ℕ × ℕ :=
  ((words s).idxOf (L z), (words s).idxOf (R z), 1)

/-- The entries in the win table from one input to the decider in `def:normal-game`. -/
def row (s t : ℕ) (D : List Bool → List Bool → List Bool → List Bool → Bool)
    (x y a b : List Bool) : List (ℕ × ℕ × ℕ × ℕ) :=
  if D x y a b then
    [((words s).idxOf x, (words s).idxOf y, (answers t).idxOf a, (answers t).idxOf b)]
  else []

/-- The finite description of `def:normal-game`. Both sampling maps are evaluated on the
same seed. This construction is for computability, with no efficiency claim. -/
def table (s t : ℕ) (L R : List Bool → List Bool)
    (D : List Bool → List Bool → List Bool → List Bool → Bool) : CGame where
  nX := (words s).length
  nY := (words s).length
  nA := (answers t).length
  nB := (answers t).length
  weights := (words s).map (sample s L R)
  wins := (words s).flatMap fun x => (words s).flatMap fun y =>
    (answers t).flatMap fun a => (answers t).flatMap fun b => row s t D x y a b

private theorem count_samples (s : ℕ) (L R : List Bool → List Bool)
    (x y : ℕ) (zs : List (List Bool)) :
    (((zs.map (sample s L R)).filter fun e => e.1 = x ∧ e.2.1 = y).map fun e =>
      e.2.2).sum =
      (zs.map fun z =>
        if (words s).idxOf (L z) = x ∧ (words s).idxOf (R z) = y then 1 else 0).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons, List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : (words s).idxOf (L z) = x ∧ (words s).idxOf (R z) = y
    · simp only [sample, h, true_and, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih]
    · simp only [sample, h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih

variable {s : ℕ} {X : Type} (Q : Alphabet X (words s)) (t : ℕ)
  (L R : List Bool → List Bool) (D : List Bool → List Bool → List Bool → List Bool → Bool)

/-- The integer weight counts the fiber of the joint sampler in `def:sampler-sample`. -/
theorem weight [Fintype X] [DecidableEq X] (l r : X → X)
    (hl : ∀ z, L (Q.code z) = Q.code (l z)) (hr : ∀ z, R (Q.code z) = Q.code (r z))
    (x y : X) :
    (table s t L R D).weight (Q.index x) (Q.index y) =
      (Finset.univ.filter fun z => l z = x ∧ r z = y).card := by
  unfold CGame.weight
  change ((((words s).map (sample s L R)).filter _).map _).sum = _
  rw [count_samples, Q.sum_map, Finset.card_filter]
  simp only [hl, hr, Alphabet.index_val, Q.idxOf_eq]

private theorem row_mem (x y a b : List Bool) (i j u v : ℕ) :
    (i, j, u, v) ∈ row s t D x y a b ↔
      D x y a b = true ∧ i = (words s).idxOf x ∧ j = (words s).idxOf y ∧
        u = (answers t).idxOf a ∧ v = (answers t).idxOf b := by
  unfold row
  split <;> simp_all

/-- Exactly the tuples accepted by the decider are marked in `def:normal-game`. -/
theorem predicate (x y : X) (a b : Ans t) :
    (table s t L R D).toGame.V (Q.index x) (Q.index y)
      ((replies t).index a) ((replies t).index b) =
      D (Q.code x) (Q.code y) a.toList b.toList := by
  apply Bool.eq_iff_iff.mpr
  simp only [CGame.toGame, decide_eq_true_eq, table, List.mem_flatMap, row_mem]
  constructor
  · rintro ⟨x', hx, y', hy, a', ha, b', hb, hd, hi, hj, hu, hv⟩
    obtain ⟨x', rfl⟩ := (Q.mem _).mp hx
    obtain ⟨y', rfl⟩ := (Q.mem _).mp hy
    obtain ⟨a', rfl⟩ := ((replies t).mem _).mp ha
    obtain ⟨b', rfl⟩ := ((replies t).mem _).mp hb
    rw [(Q.idxOf_eq x x').mp hi, (Q.idxOf_eq y y').mp hj,
      ((replies t).idxOf_eq a a').mp hu, ((replies t).idxOf_eq b b').mp hv]
    exact hd
  · intro hd
    exact ⟨_, Q.code_mem x, _, Q.code_mem y, _, (replies t).code_mem a,
      _, (replies t).code_mem b, hd, rfl, rfl, rfl, rfl⟩

end MIPStar.Tables
