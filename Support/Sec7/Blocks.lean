import Support.Sec7.Trace

/-!
Block estimates with no cardinality loss in the number of pieces.
The label chosen in each piece may depend on the entire family.
-/
noncomputable section
open Finset
namespace Sec7

structure Resolution (ι A : Type*) [Fintype ι] [Ring A] [StarRing A] where
  p : ι → A
  proj : ∀ i, Proj (p i)
  orth : ∀ i j, i ≠ j → p i * p j = 0
  total : ∑ i, p i = 1

namespace Resolution
variable {A ι J : Type*} [Ring A] [StarRing A] [Fintype ι] [Fintype J]
  (P : Resolution ι A) (t : Tr A)

def block (u : ι → A) : A := ∑ i, P.p i * u i * P.p i

lemma Q_left (a : ι → A) :
    t.Q (∑ i, P.p i * a i) = ∑ i, t.Q (P.p i * a i) := by
  apply t.orth_sum
  intro i j h
  rw [star_mul, (P.proj i).symm, mul_assoc, ← mul_assoc (P.p i), P.orth i j h,
    zero_mul, mul_zero]

lemma Q_right (a : ι → A) :
    t.Q (∑ i, a i * P.p i) = ∑ i, t.Q (a i * P.p i) := by
  apply t.orth_sum'
  intro i j h
  rw [star_mul, (P.proj j).symm, mul_assoc, ← mul_assoc (P.p i), P.orth i j h,
    zero_mul, mul_zero]

lemma Q_block (a : ι → A) :
    t.Q (P.block a) = ∑ i, t.Q (P.p i * a i * P.p i) :=
  P.Q_right t (fun i => P.p i * a i)

lemma split (x : A) : ∑ i, t.Q (P.p i * x) = t.Q x := by
  rw [← P.Q_left t (fun _ => x), ← sum_mul, P.total, one_mul]

/-- All pieces using a given label together cost at most one copy of its error. -/
lemma grouped (a : J → A) (pick : ι → J) :
    t.Q (P.block fun i => a (pick i)) ≤ ∑ j, t.Q (a j) := by
  rw [P.Q_block]
  calc
    _ ≤ ∑ i, ∑ j, t.Q (P.p i * a j) := by
      refine sum_le_sum fun i _ => (t.proj_right (P.proj i) _).trans ?_
      exact single_le_sum (f := fun j => t.Q (P.p i * a j))
        (fun j _ => t.nn _) (mem_univ (pick i))
    _ = _ := by rw [sum_comm]; simp only [P.split]

lemma block_one : (P.block fun _ => 1) = 1 := by
  unfold block
  simp only [mul_one, fun i => (P.proj i).sq, P.total]

lemma block_sub (a b : ι → A) :
    P.block a - P.block b = P.block (fun i => a i - b i) := by
  simp only [block, mul_sub, sub_mul, sum_sub_distrib]

lemma block_star (u : ι → A) :
    star (P.block u) = P.block (fun i => star (u i)) := by
  simp only [block, star_sum, star_mul, fun i => (P.proj i).symm, mul_assoc]

lemma block_mul (u v : ι → A) : P.block u * P.block v =
    P.block (fun i => u i * P.p i * v i) := by
  classical
  unfold block
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_eq_single i]
  · simp only [mul_assoc, ← mul_assoc (P.p i) (P.p i), (P.proj i).sq]
  · intro j _ hj
    rw [mul_assoc, mul_assoc (P.p j), ← mul_assoc (P.p i) (P.p j),
      P.orth i j (Ne.symm hj), zero_mul, mul_zero]
  · simp

lemma multiplicative (u v : ι → A) (hu : ∀ i, Un (u i)) :
    t.Q (P.block u * P.block v - P.block (fun i => u i * v i)) ≤
      ∑ i, t.Q (bracket (P.p i) (v i)) := by
  rw [P.block_mul, P.block_sub, P.Q_block]
  refine sum_le_sum fun i _ => ?_
  have e : P.p i * (u i * P.p i * v i - u i * v i) * P.p i =
      P.p i * (u i * bracket (P.p i) (v i)) * P.p i := by
    simp only [bracket, mul_sub, sub_mul, mul_assoc, (P.proj i).sq]
  rw [e]
  exact (t.proj_right (P.proj i) _).trans
    ((t.proj_left (P.proj i) _).trans (t.un_left (hu i) _).le)

lemma unit_defect (u : ι → A) (hu : ∀ i, Un (u i)) :
    t.Q (star (P.block u) * P.block u - 1) ≤
      ∑ i, t.Q (bracket (P.p i) (u i)) := by
  have hs (i) : Un (star (u i)) :=
    ⟨by simpa using (hu i).right, by simpa using (hu i).left⟩
  rw [P.block_star]
  simpa only [fun i => (hu i).left, P.block_one] using
    P.multiplicative t (fun i => star (u i)) u hs

lemma self_defect (w : J → A) (pick : ι → J) (hw : ∀ j, Un (w j)) :
    t.Q (star (P.block fun i => w (pick i)) - P.block fun i => w (pick i)) ≤
      ∑ j, t.Q (w j * w j - 1) := by
  rw [P.block_star, P.block_sub]
  refine (P.grouped t (fun j => star (w j) - w j) pick).trans ?_
  refine sum_le_sum fun j _ => ?_
  rw [← t.un_right (hw j), sub_mul, (hw j).left, t.Q_sub_swap]
end Resolution
end Sec7
