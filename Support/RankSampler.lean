import Mathlib.Algebra.BigOperators.Fin
import Support.Sec4.Characters
import Mathlib.Tactic.FinCases

/-! A hyperplane sampler on *arbitrary* bounded functions on pairs. The
covariance kernel is entrywise nonnegative, with constant row sums. -/
noncomputable section
open Finset Sign Sec4.Characters
namespace RankSampler
variable {m : ℕ}

/-- The three nonzero combinations, with multiplicities even for dependent pairs. -/
def label (x : V m × V m) : Fin 3 → V m
  | 0 => x.1
  | 1 => x.2
  | 2 => x.1 + x.2

def kernel (t : V m) (x : V m × V m) : ℝ :=
  (1 + chi t x.1) * (1 + chi t x.2) - 1

theorem expand (t : V m) (x : V m × V m) :
    kernel t x = ∑ i : Fin 3, chi t (label x i) := by
  simp [kernel, Fin.sum_univ_succ, label, chi_add]
  ring

theorem collision (x y : V m × V m) :
    ∑ t, kernel t x * kernel t y =
    ∑ i : Fin 3, ∑ j : Fin 3, if label x i = label y j then Sign.size (V m) else 0 := by
  simp only [expand, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => ortho m _ _)

private theorem fiber (z : V m) (j : Fin 3) :
    (∑ y : V m × V m, if z = label y j then Sign.size (V m) else 0)
      = Sign.size (V m) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have eq (u v : V m) : z = u + v ↔ z - u = v := by
    rw [add_comm, sub_eq_iff_eq_add]
  fin_cases j
  · rw [sum_comm]
    simp [label, Sign.size, sq]
  · simp [label, Sign.size, sq]
  · simp [label, eq, Sign.size, sq]

theorem row (x : V m × V m) :
    (∑ y, ∑ t, kernel t x * kernel t y) = 9 * Sign.size (V m) ^ 2 := by
  simp only [collision]
  rw [sum_comm]
  have h (i : Fin 3) :
      (∑ y, ∑ j, if label x i = label y j then Sign.size (V m) else 0)
      = 3 * Sign.size (V m) ^ 2 := by
    rw [sum_comm]
    simp [fiber]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- Divide by N^5 for mean squared fluctuation ≤ 9 mean(f) / N. -/
theorem sampler (f : V m × V m → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ t, (∑ x, f x * kernel t x)^2) ≤ 9 * Sign.size (V m)^2 * ∑ x, f x := by
  have h (x y : V m × V m) :
      (∑ t, (f x * kernel t x) * (f y * kernel t y))
      ≤ f x * ∑ t, kernel t x * kernel t y := by
    have pos : 0 ≤ ∑ t, kernel t x * kernel t y := by
      rw [collision]
      apply sum_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      split <;> simp [Sign.size]
    simp_rw [mul_mul_mul_comm (f x) _ (f y), ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hf x).1 (hf y).2) pos
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  refine (sum_le_sum (fun y _ => h x y)).trans ?_
  rw [← mul_sum, row, sq]
  exact le_of_eq (mul_comm _ _)

end RankSampler
