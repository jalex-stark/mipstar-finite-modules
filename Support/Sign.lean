import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.End

/-!
Two finite Fourier inequalities used in the correction lemma.
The hypotheses are the real character table identities. We work with
unnormalized sums and leave the elementary probability conversions explicit.
-/
noncomputable section
open Finset
namespace Sign
variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
abbrev size (V : Type) [Fintype V] : ℝ := Fintype.card V

def trans (c : L → V → ℝ) (h : V → ℝ) (t : L) := ∑ x, h x * c t x

def ortho (c : L → V → ℝ) : Prop :=
  ∀ x y, ∑ t, c t x * c t y = if x = y then size V else 0

variable {c : L → V → ℝ}

theorem invert (oc : ortho c) (h : V → ℝ) (x : V) :
    ∑ t, trans c h t * c t x = size V * h x := by
  simp only [trans, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, oc _ _]
  simp [mul_ite, mul_comm]

theorem parseval (oc : ortho c) (h : V → ℝ) :
    ∑ t, (trans c h t)^2 = size V * ∑ x, (h x)^2 := by
  calc
    _ = ∑ t, ∑ x, h x * (trans c h t * c t x) := by
      apply sum_congr rfl
      intro t _
      rw [sq]
      conv_lhs => rhs; unfold trans
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum, invert oc]
      ring

variable [AddCommGroup V]

def triple (h : V → ℝ) : ℝ := ∑ x, ∑ y, h x * h y * h (x+y)

theorem third (oc : ortho c) (ch : ∀ t x y, c t (x+y) = c t x * c t y)
    (h : V → ℝ) : ∑ t, trans c h t ^ 3 = size V * triple h := by
  calc
    _ = ∑ t, ∑ x, ∑ y, h x * h y * (trans c h t * c t (x+y)) := by
      apply sum_congr rfl
      intro t _
      rw [pow_succ, sq]
      conv_lhs => lhs; unfold trans
      rw [sum_mul_sum, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [sum_mul]
      apply sum_congr rfl
      intro y _
      rw [ch]
      ring
    _ = _ := by
      rw [sum_comm, triple, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum, invert oc]
      ring

/-- For the table of real characters and a sign function h, the
maximum character correlation dominates the additive test correlation.
Divide both sides by |V|^2. -/
theorem decode [Nonempty L] (oc : ortho c)
    (ch : ∀ t x y, c t (x+y) = c t x * c t y)
    (h : V → ℝ) (sg : ∀ x, (h x)^2 = 1) :
    ∃ t, triple h ≤ size V * trans c h t := by
  obtain ⟨t,_,ht⟩ := exists_max_image univ (trans c h) univ_nonempty
  refine ⟨t, ?_⟩
  have hN : 0 < size V := by
    exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hN
  calc
    _ = ∑ u, trans c h u ^ 3 := (third oc ch h).symm
    _ ≤ ∑ u, (trans c h u)^2 * trans c h t := by
      apply sum_le_sum
      intro u hu
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (ht u hu) (sq_nonneg _)
    _ = _ := by
      rw [← sum_mul, parseval oc]
      simp only [sg, sum_const, card_univ, nsmul_eq_mul, mul_one]
      unfold size
      ring

def marginal (f : V → V → ℝ) (x : V) := ∑ y, f x y
def fluct (c : L → V → ℝ) (f : V → V → ℝ) (t : L) :=
  (∑ x, ∑ y, f x y * (1+c t x) * (1+c t y)) - ∑ x, ∑ y, f x y

omit [DecidableEq V] [Fintype L] in
theorem expand (ch : ∀ t x y, c t (x+y) = c t x * c t y)
    (f : V → V → ℝ) (swap : ∀ x y, f x y = f y x)
    (shear : ∀ x y, f x y = f x (x+y)) (t : L) :
    fluct c f t = 3 * trans c (marginal f) t := by
  have hx : ∑ x, ∑ y, f x y * c t x = trans c (marginal f) t := by
    simp only [trans, marginal, sum_mul]
  have hy : ∑ x, ∑ y, f x y * c t y = trans c (marginal f) t := by
    rw [sum_comm, ← hx]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    rw [swap x y]
  have hz : ∑ x, ∑ y, f x y * c t (x+y) = trans c (marginal f) t := by
    rw [← hy]
    apply sum_congr rfl
    intro x _
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro y
    change f x y * c t (x+y) = f x (x+y) * c t (x+y)
    rw [← shear x y]
  have per (x y : V) : f x y * (1+c t x) * (1+c t y) =
      f x y + f x y*c t x + f x y*c t y + f x y*c t (x+y) := by
    rw [ch]
    ring
  simp only [fluct, per, sum_add_distrib, hx, hy, hz]
  ring

/-- Divide by |V|^5 for the normalized inequality when |L|=|V|.
For a nontrivial character t the weighted average is the additive test
on the associated hyperplane. -/
theorem hyperplane (oc : ortho c)
    (ch : ∀ t x y, c t (x+y) = c t x * c t y)
    (f : V → V → ℝ) (swap : ∀ x y, f x y = f y x)
    (shear : ∀ x y, f x y = f x (x+y)) (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) :
    ∑ t, fluct c f t ^ 2 ≤ 9 * size V ^ 2 * ∑ x, ∑ y, f x y := by
  have hN : 0 < size V := by exact_mod_cast Fintype.card_pos
  have hm (x : V) : marginal f x ^ 2 ≤ size V * marginal f x := by
    have lo : 0 ≤ marginal f x :=
      sum_nonneg (fun y _ => (hf x y).1)
    have hi : marginal f x ≤ size V := by
      calc
        _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum (fun y _ => (hf x y).2)
        _ = _ := by simp [size]
    rw [sq]
    exact mul_le_mul_of_nonneg_right hi lo
  simp only [expand ch f swap shear, mul_pow]
  rw [← mul_sum, parseval oc]
  calc
    _ ≤ 3^2 * (size V * ∑ x, size V * marginal f x) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => hm x)) hN.le)
        (sq_nonneg _)
    _ = _ := by
      rw [← mul_sum]
      unfold marginal
      ring

def errors (h : V → ℝ) (x y : V) : ℝ :=
  if h (x+y) = h x * h y then 0 else 1

def miss (u v : ℝ) : ℝ := if u = v then 0 else 1

private theorem sign_formula {u v : ℝ} (hu : u^2 = 1) (hv : v^2 = 1) :
    2 * miss u v = 1 - u*v := by
  have su : u = 1 ∨ u = -1 := by
    have h : (u-1)*(u+1) = 0 := by linarith
    rcases mul_eq_zero.mp h with l|r
    · left; linarith
    · right; linarith
  have sv : v = 1 ∨ v = -1 := by
    have h : (v-1)*(v+1) = 0 := by linarith
    rcases mul_eq_zero.mp h with l|r
    · left; linarith
    · right; linarith
  rcases su with rfl | rfl <;> rcases sv with rfl | rfl <;> norm_num [miss]

/-- The number of errors of the nearest character, multiplied by |V|,
is at most the number of failures of the additive test. -/
theorem correct [Nonempty L] (oc : ortho c) (sgc : ∀ t x, c t x ^ 2 = 1)
    (ch : ∀ t x y, c t (x+y) = c t x * c t y)
    (h : V → ℝ) (sg : ∀ x, (h x)^2 = 1) :
    ∃ t, size V * ∑ x, miss (h x) (c t x) ≤ ∑ x, ∑ y, errors h x y := by
  obtain ⟨t,ht⟩ := decode oc ch h sg
  have a : 2 * (∑ x, miss (h x) (c t x)) = size V - trans c h t := by
    rw [mul_sum]
    simp only [sign_formula (sg _) (sgc _ _), sum_sub_distrib, sum_const,
      nsmul_eq_mul, card_univ, mul_one, size, trans]
  have b : 2 * (∑ x, ∑ y, errors h x y) = size V * size V - triple h := by
    have he (x y : V) : 2 * errors h x y = 1 - h x * h y * h (x+y) := by
      change 2 * miss (h (x+y)) (h x * h y) = _
      rw [sign_formula (sg _) (by rw [mul_pow, sg, sg, one_mul])]
      ring
    simp only [mul_sum, he, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
      mul_one, size, triple]
  exact ⟨t, by linarith [congrArg (fun z => size V * z) a]⟩

/-- Variance bound specialized to the binary additive test. -/
theorem binary_variance (oc : ortho c)
    (ch : ∀ t x y, c t (x+y) = c t x * c t y)
    (dbl : ∀ x : V, x+x = 0) (h : V → ℝ) (sg : ∀ x, h x ^ 2 = 1) :
    ∑ t, fluct c (errors h) t ^ 2 ≤
    9 * size V ^ 2 * ∑ x, ∑ y, errors h x y := by
  apply hyperplane oc ch
  · intro x y
    unfold errors
    rw [add_comm, mul_comm]
  · intro x y
    have iffEq : h (x+y) = h x * h y ↔ h y = h x * h (x+y) := by
      constructor
      · intro e
        rw [e, ← mul_assoc, ← sq, sg, one_mul]
      · intro e
        calc
          _ = h x * (h x * h (x+y)) := by rw [← mul_assoc, ← sq, sg, one_mul]
          _ = _ := congrArg (fun z => h x * z) e.symm
    unfold errors
    rw [← add_assoc, dbl, zero_add]
    simp only [iffEq]
  · intro x y
    unfold errors
    split <;> norm_num

end Sign
