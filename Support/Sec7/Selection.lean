import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Selecting one piece for all tests

The weights are probabilities of pieces. Each test error and the signal are
conditional probabilities inside a piece. A type may have any finite set of
instances, even no instances. Fixed relators can use a singleton instance set.

The hypothesis bounds the weighted failure for every assignment of one
instance per piece. The conclusion controls every instance on one positive
weight piece outside the exceptional set, with signal at least one quarter.
There is no factor depending on the number of pieces or suffix instances.
-/

namespace Sec7.Selection

open Finset

variable {I T K : Type*} [Fintype I]

/-- The same assignment realizes all pointwise maxima and the maximum
weighted error. Its construction allows different instances on every piece. -/
theorem worstAssignment [Fintype K] [Nonempty K]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f : I → K → ℝ) :
    ∃ a : I → K, (∀ i k, f i k ≤ f i (a i)) ∧
      ∀ b : I → K, (∑ i, w i * f i (b i)) ≤ ∑ i, w i * f i (a i) := by
  classical
  have h (i : I) : ∃ k : K, ∀ l, f i l ≤ f i k := by
    obtain ⟨k, _, hk⟩ := univ.exists_max_image (f i) univ_nonempty
    exact ⟨k, fun l => hk l (mem_univ _)⟩
  let a (i : I) := (h i).choose
  have ha (i : I) (l : K) : f i l ≤ f i (a i) := (h i).choose_spec l
  exact ⟨a, ha, fun b => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (ha i (b i)) (hw i)⟩

/-- If the instance set is empty, its largest failure is taken to be zero. -/
theorem worstBound [Fintype K] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : I → K → ℝ) (hf : ∀ i k, 0 ≤ f i k)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ a : I → K, (∑ i, w i * f i (a i)) ≤ ε) :
    ∃ m : I → ℝ, (∀ i, 0 ≤ m i) ∧ (∀ i k, f i k ≤ m i) ∧
      (∑ i, w i * m i) ≤ ε := by
  classical
  by_cases hn : Nonempty K
  · letI := hn
    obtain ⟨a, ha, _⟩ := worstAssignment w hw f
    exact ⟨fun i => f i (a i), fun i => hf i (a i), ha, h a⟩
  · exact ⟨fun _ => 0, fun _ => le_rfl,
      fun _ k => (hn ⟨k⟩).elim, by simpa using hε⟩

variable [Fintype T] {S : T → Type*} [∀ t, Fintype (S t)]

/-- Sum the worst failures only over types. This step needs the hypothesis
for piece-dependent assignments separately for each type. -/
theorem scoreBound (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ∀ t, I → S t → ℝ) (hf : ∀ t i k, 0 ≤ f t i k)
    (ε : T → ℝ) (hε : ∀ t, 0 ≤ ε t)
    (h : ∀ t (a : I → S t), (∑ i, w i * f t i (a i)) ≤ ε t) :
    ∃ e : I → ℝ, (∀ i, 0 ≤ e i) ∧ (∀ t i k, f t i k ≤ e i) ∧
      (∑ i, w i * e i) ≤ ∑ t, ε t := by
  classical
  have bound (t : T) := worstBound w hw (f t) (hf t) (ε t) (hε t) (h t)
  let m (t : T) := (bound t).choose
  have hm (t : T) (i : I) : 0 ≤ m t i := (bound t).choose_spec.1 i
  refine ⟨fun i => ∑ t, m t i, fun i => sum_nonneg fun t _ => hm t i, ?_, ?_⟩
  · intro t i k
    exact ((bound t).choose_spec.2.1 i k).trans
      (single_le_sum (f := fun s => m s i) (fun s _ => hm s i) (mem_univ t))
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun t _ => (bound t).choose_spec.2.2

variable [DecidableEq I]

/-- A signal of mean at least 7/16 forces at least 1/8 mass outside the
bad pieces with conditional signal at least 1/4, if the bad mass is ≤ 1/8. -/
theorem signalMass (w signal : I → ℝ) (bad : Finset I)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hs : ∀ i, signal i ≤ 1) (hmean : 7 / 16 ≤ ∑ i, w i * signal i)
    (hbad : (∑ i ∈ bad, w i) ≤ 1 / 8) :
    1 / 8 ≤ ∑ i ∈ univ.filter (fun i => i ∉ bad ∧ 1 / 4 ≤ signal i ∧ 0 < w i), w i := by
  let good := univ.filter (fun i => i ∉ bad ∧ 1 / 4 ≤ signal i ∧ 0 < w i)
  have hp (i : I) : w i * signal i ≤ (1 / 4) * w i +
      (3 / 4) * (if i ∈ bad then w i else 0) +
      (3 / 4) * (if i ∈ good then w i else 0) := by
    have hu := mul_le_mul_of_nonneg_left (hs i) (hw i)
    by_cases hb : i ∈ bad
    · have hn : i ∉ good := fun hi => (mem_filter.mp hi).2.1 hb
      rw [if_pos hb, if_neg hn]
      linarith
    rw [if_neg hb]
    by_cases hg : i ∈ good
    · rw [if_pos hg]
      linarith
    rw [if_neg hg]
    by_cases hwpos : 0 < w i
    · have hlo : signal i < 1 / 4 := lt_of_not_ge fun hi =>
        hg (mem_filter.mpr ⟨mem_univ i, hb, hi, hwpos⟩)
      linarith [mul_le_mul_of_nonneg_left hlo.le (hw i)]
    · have hzero := le_antisymm (le_of_not_gt hwpos) (hw i)
      simp [hzero]
  have hsum := sum_le_sum (s := univ) fun i _ => hp i
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    univ_inter, hw1] at hsum
  change 1 / 8 ≤ ∑ i ∈ good, w i
  linarith

/-- Explicit finite form of the simultaneous selection step.
The mean threshold leaves a 1/16 margin below the limiting signal 1/2.
The error factor 8 depends only on the mass guaranteed by that margin. -/
theorem simultaneousSelection (w signal : I → ℝ) (bad : Finset I)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hs : ∀ i, signal i ≤ 1) (hmean : 7 / 16 ≤ ∑ i, w i * signal i)
    (hbad : (∑ i ∈ bad, w i) ≤ 1 / 8)
    (f : ∀ t, I → S t → ℝ) (hf : ∀ t i k, 0 ≤ f t i k)
    (ε : T → ℝ) (hε : ∀ t, 0 ≤ ε t)
    (h : ∀ t (a : I → S t), (∑ i, w i * f t i (a i)) ≤ ε t) :
    ∃ i, i ∉ bad ∧ 0 < w i ∧ 1 / 4 ≤ signal i ∧
      ∀ t k, f t i k ≤ 8 * ∑ u, ε u := by
  obtain ⟨e, he, hf_le, hsum⟩ := scoreBound w hw f hf ε hε h
  let good := univ.filter (fun i => i ∉ bad ∧ 1 / 4 ≤ signal i ∧ 0 < w i)
  have hm : 1 / 8 ≤ ∑ i ∈ good, w i := signalMass w signal bad hw hw1 hs hmean hbad
  have hne : good.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hm
    linarith
  obtain ⟨i, hi, hmin⟩ := good.exists_min_image e hne
  obtain ⟨hb, hsig, hpos⟩ := (mem_filter.mp hi).2
  refine ⟨i, hb, hpos, hsig, fun t k => (hf_le t i k).trans ?_⟩
  have havg : (1 / 8) * e i ≤ ∑ u, ε u := calc
    _ ≤ (∑ j ∈ good, w j) * e i := mul_le_mul_of_nonneg_right hm (he i)
    _ = ∑ j ∈ good, w j * e i := sum_mul _ _ _
    _ ≤ ∑ j ∈ good, w j * e j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j hj) (hw j)
    _ ≤ ∑ j, w j * e j := sum_le_sum_of_subset_of_nonneg (subset_univ good)
      fun j _ _ => mul_nonneg (hw j) (he j)
    _ ≤ ∑ u, ε u := hsum
  linarith


end Sec7.Selection
