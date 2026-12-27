import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Matching the weighted atoms in Section 7

A nonnegative overlap matrix with prescribed positive marginals yields a partial
matching by mutual maxima. The total missed overlap and the absolute discrepancy
of matched marginal weights are each bounded by the sum of the two collision
defects. The two index types and their marginals may differ.
-/

noncomputable section
open Finset
namespace Sec7.Matching

variable {A B : Type*}

/-- The weighted probability that two draws from a conditional distribution differ. -/
def collision [Fintype B] (w : ℝ) (p : B → ℝ) : ℝ :=
  w * (1 - ∑ b, (p b / w) ^ 2)

/-- Mutual choices give at most one incident edge on either side, including under ties. -/
theorem partialMatching (f : A → B) (g : B → A) :
    (∀ a b b', (f a = b ∧ g b = a) → (f a = b' ∧ g b' = a) → b = b') ∧
    (∀ a a' b, (f a = b ∧ g b = a) → (f a' = b ∧ g b = a') → a = a') :=
  ⟨fun _ _ _ h h' => h.1.symm.trans h'.1, fun _ _ _ h h' => h.2.symm.trans h'.2⟩

private theorem maximum_exists [Fintype B] [Nonempty B] (p : B → ℝ) :
    ∃ j, ∀ i, p i ≤ p j := by
  obtain ⟨j, _, hj⟩ := univ.exists_max_image p univ_nonempty
  exact ⟨j, fun i => hj i (mem_univ i)⟩

/-- Charge all lost mass either to the excluded entries or to the chosen entry. -/
private theorem oneSide [Fintype B] [DecidableEq B] (w : ℝ) (p : B → ℝ)
    (hw : 0 < w) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = w)
    (j : B) (hj : ∀ i, p i ≤ p j) :
    (∑ i, if j = i then 0 else p i) ≤ collision w p ∧
    (∑ i, if j = i then w - p i else 0) ≤ collision w p := by
  have hc : ∑ i, (p i / w) ^ 2 ≤ p j / w := by
    calc
      _ ≤ ∑ i, (p i / w) * (p j / w) := by
        apply sum_le_sum
        intro i _
        rw [sq]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hj i) hw.le)
          (div_nonneg (hp i) hw.le)
      _ = _ := by rw [← sum_mul, ← sum_div, hs, div_self hw.ne', one_mul]
  have hd : w - p j ≤ collision w p := by
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1) hw.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hw.ne'] at h
    exact h
  constructor
  · calc
      _ = ∑ i, (p i - (if j = i then p i else 0)) := by
        apply sum_congr rfl
        intro i _
        by_cases e : j = i <;> simp [e]
      _ = w - p j := by rw [sum_sub_distrib, hs]; simp
      _ ≤ _ := hd
  · simpa using hd

private theorem boundByCharges [Fintype A] [Fintype B]
    (u : A → B → ℝ) (v : B → A → ℝ) {cost : A → B → ℝ} {x y : ℝ}
    (hu : ∑ a, ∑ b, u a b ≤ x) (hv : ∑ b, ∑ a, v b a ≤ y)
    (hc : ∀ a b, cost a b ≤ u a b + v b a) :
    ∑ a, ∑ b, cost a b ≤ x + y := by
  calc
    _ ≤ ∑ a, ∑ b, (u a b + v b a) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => hc a b
    _ = (∑ a, ∑ b, u a b) + ∑ b, ∑ a, v b a := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun a b => v b a)]
    _ ≤ _ := add_le_add hu hv

/-- For a finite coupling, the mutual maximizers lose at most the sum of both
collision bounds. The same bound controls the discrepancy on all retained edges. -/
theorem mutualMatching [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [DecidableEq A] [DecidableEq B]
    (p : A → B → ℝ) (w : A → ℝ) (v : B → ℝ)
    (hp : ∀ a b, 0 ≤ p a b) (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b)
    (hr : ∀ a, ∑ b, p a b = w a) (hc : ∀ b, ∑ a, p a b = v b)
    (ε δ : ℝ) (hε : ∑ a, collision (w a) (p a) ≤ ε)
    (hδ : ∑ b, collision (v b) (fun a => p a b) ≤ δ) :
    ∃ (f : A → B) (g : B → A),
      (∀ a b, p a b ≤ p a (f a)) ∧ (∀ b a, p a b ≤ p (g b) b) ∧
      (∑ a, ∑ b, if f a = b ∧ g b = a then 0 else p a b) ≤ ε + δ ∧
      (∑ a, ∑ b, if f a = b ∧ g b = a then |w a - v b| else 0) ≤ ε + δ := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun a => maximum_exists (p a))
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (fun b => maximum_exists (fun a => p a b))
  have row := fun a => oneSide (w a) (p a) (hw a) (hp a) (hr a) (f a) (hf a)
  have col := fun b => oneSide (v b) (fun a => p a b) (hv b) (fun a => hp a b)
    (hc b) (g b) (hg b)
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · refine boundByCharges (fun a b => if f a = b then 0 else p a b)
      (fun b a => if g b = a then 0 else p a b)
      ((sum_le_sum fun a _ => (row a).1).trans hε)
      ((sum_le_sum fun b _ => (col b).1).trans hδ) ?_
    intro a b
    by_cases e : f a = b <;> by_cases e' : g b = a <;> simp [e, e', hp]
  · refine boundByCharges (fun a b => if f a = b then w a - p a b else 0)
      (fun b a => if g b = a then v b - p a b else 0)
      ((sum_le_sum fun a _ => (row a).2).trans hε)
      ((sum_le_sum fun b _ => (col b).2).trans hδ) ?_
    intro a b
    have ha : p a b ≤ w a := (single_le_sum (f := p a)
      (fun i _ => hp a i) (mem_univ b)).trans_eq (hr a)
    have hb : p a b ≤ v b := (single_le_sum (f := fun i => p i b)
      (fun i _ => hp i b) (mem_univ a)).trans_eq (hc b)
    by_cases e : f a = b <;> by_cases e' : g b = a
    · simp only [if_pos (And.intro e e'), if_pos e, if_pos e']
      exact abs_le.mpr ⟨by linarith only [ha, hb], by linarith only [ha, hb]⟩
    · simp only [if_neg (show ¬(f a = b ∧ g b = a) from fun h => e' h.2),
        if_pos e, if_neg e', add_zero]
      exact sub_nonneg.mpr ha
    · simp only [if_neg (show ¬(f a = b ∧ g b = a) from fun h => e h.1),
        if_neg e, if_pos e', zero_add]
      exact sub_nonneg.mpr hb
    · simp [e, e']


end Sec7.Matching
