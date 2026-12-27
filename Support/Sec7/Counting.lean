import Support.Sec7.Transport

/-!
# Counting probabilities on a selected piece

We first exclude pieces of high conditional relator error using their original
trace weights. On a surviving piece a pairwise ratio bound on atom weights
compares every conditional probability with the ordinary counting fraction.
The estimates also cover zero total relator error and empty relator lists.
-/
noncomputable section
namespace Sec7.Counting
open Finset TestBridge

variable {α I A G Λ : Type*}

def charge (b : Bool) : ℝ := if b then 0 else 1

/-- The normalized count of atoms failing a Boolean predicate. -/
def failure (s : Finset α) (ok : α → Bool) : ℝ :=
  (∑ a ∈ s, charge (ok a)) / (s.card : ℝ)

lemma failure_card (s : Finset α) (ok : α → Bool) :
    failure s ok = ((s.filter (fun a => ok a = false)).card : ℝ) / s.card := by
  unfold failure
  congr 1
  calc
    _ = ∑ _ ∈ s.filter (fun a => ok a = false), (1 : ℝ) := by
      rw [sum_filter]
      exact sum_congr rfl fun a _ => by cases ok a <;> simp [charge]
    _ = _ := by simp

variable [Fintype α] [DecidableEq I] (piece : α → I)

def fiber (i : I) := univ.filter (fun a => piece a = i)

@[simp] lemma mem_fiber (a : α) (i : I) : a ∈ fiber piece i ↔ piece a = i := by
  simp [fiber]

/-- A ratio bound between every two weights in a piece is enough in both
directions. Neither estimate divides by the minimum atom weight. -/
lemma compare_fractions (w : α → ℝ) (R : ℝ)
    (ratio : ∀ a b, piece a = piece b → w a ≤ R * w b)
    (i : I) (hp : 0 < ∑ a ∈ fiber piece i, w a) (ok : α → Bool) :
    let s := fiber piece i
    let p := (∑ a ∈ s, if ok a then 0 else w a) / ∑ a ∈ s, w a
    failure s ok ≤ R * p ∧ p ≤ R * failure s ok := by
  intro s p
  have hne : s.Nonempty := by
    by_contra h
    change 0 < ∑ a ∈ s, w a at hp
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hp
    exact lt_irrefl _ hp
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hr (a b : α) (ha : a ∈ s) (hb : b ∈ s) : w a ≤ R * w b :=
    ratio a b (((mem_fiber piece a i).mp ha).trans ((mem_fiber piece b i).mp hb).symm)
  unfold p failure
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hn hp, mul_assoc, sum_mul, sum_mul, mul_sum]
    refine sum_le_sum fun a ha => ?_
    cases ok a
    · have h := sum_le_sum (s := s) fun b hb => hr b a hb ha
      simpa only [charge, Bool.false_eq_true, ↓reduceIte, one_mul,
        sum_const, nsmul_eq_mul, mul_comm, mul_assoc, mul_left_comm] using h
    · simp [charge]
  · rw [← mul_div_assoc, div_le_div_iff₀ hp hn, mul_assoc, sum_mul, sum_mul, mul_sum]
    refine sum_le_sum fun a ha => ?_
    cases ok a
    · have h := sum_le_sum (s := s) fun b hb => hr a b ha hb
      simpa only [charge, Bool.false_eq_true, ↓reduceIte, one_mul,
        sum_const, nsmul_eq_mul, ← mul_sum, mul_comm] using h
    · simp [charge]

variable [Fintype I] [Ring A] [StarRing A] (E : Resolution α A)
  (P : Resolution I A) (t : Tr A)

theorem transfer_counting (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (R : ℝ) (ratio : ∀ a b, piece a = piece b → t.τ (E.p a) ≤ R * t.τ (E.p b))
    (i : I) (hp : 0 < t.τ (P.p i)) (ok : α → Bool) :
    failure (fiber piece i) ok ≤ R * Extract.conditional E P t piece ok i ∧
    Extract.conditional E P t piece ok i ≤ R * failure (fiber piece i) ok := by
  have hw : (∑ a ∈ fiber piece i, t.τ (E.p a)) = t.τ (P.p i) :=
    Extract.piece_trace E P t piece hle i
  have h := compare_fractions piece (fun a => t.τ (E.p a)) R ratio i
    (by rw [hw]; exact hp) ok
  dsimp only at h
  rw [hw] at h
  exact h

variable [Fintype Λ]

/-- Discard at most 1/16 additional mass. The strict threshold and the
positive-weight guard avoid dividing by a possibly zero total error. -/
lemma filter_bad (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (bad : Finset I) (hbad : (∑ i ∈ bad, p i) ≤ 1 / 16)
    (f : Λ → I → ℝ) (hf : ∀ l i, 0 ≤ f l i)
    (b : Λ → ℝ) (h : ∀ l, (∑ i, p i * f l i) ≤ b l) :
    ∃ B : Finset I, bad ⊆ B ∧ (∑ i ∈ B, p i) ≤ 1 / 8 ∧
      ∀ i ∉ B, 0 < p i → ∀ l, f l i ≤ 16 * ∑ k, b k := by
  let score i := ∑ l, f l i
  let total := ∑ l, b l
  let high := univ.filter (fun i => 0 < p i ∧ 16 * total < score i)
  have hmean : (∑ i, p i * score i) ≤ total := by
    simp only [score, mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun l _ => h l
  have hn (i) : 0 ≤ p i * score i :=
    mul_nonneg (hp i) (sum_nonneg fun l _ => hf l i)
  have ht : 0 ≤ total := (sum_nonneg fun i _ => hn i).trans hmean
  have hm : (∑ i ∈ high, p i) ≤ 1 / 16 := by
    by_cases hne : high.Nonempty
    · have hlt : (∑ i ∈ high, p i) * (16 * total) < total := calc
        _ = ∑ i ∈ high, p i * (16 * total) := sum_mul _ _ _
        _ < ∑ i ∈ high, p i * score i := sum_lt_sum_of_nonempty hne fun i hi =>
          mul_lt_mul_of_pos_left (mem_filter.mp hi).2.2 (mem_filter.mp hi).2.1
        _ ≤ ∑ i, p i * score i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun i _ _ => hn i
        _ ≤ total := hmean
      by_contra! hlarge
      have hmul := mul_le_mul_of_nonneg_right hlarge.le ht
      linarith only [hmul, hlt]
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      norm_num
  refine ⟨bad ∪ high, subset_union_left, ?_, ?_⟩
  · have hnn : 0 ≤ ∑ i ∈ bad ∩ high, p i := sum_nonneg fun i _ => hp i
    have hid : (∑ i ∈ bad ∪ high, p i) + (∑ i ∈ bad ∩ high, p i) =
        (∑ i ∈ bad, p i) + ∑ i ∈ high, p i := sum_union_inter
    linarith only [hid, hbad, hm, hnn]
  · intro i hi hpos l
    have hscore : score i ≤ 16 * total := le_of_not_gt fun hx =>
      hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hpos, hx⟩))
    exact (single_le_sum (f := fun k => f k i) (fun k _ => hf k i) (mem_univ l)).trans hscore

variable [DecidableEq α] (U : G → A) (π : G → Equiv.Perm α) (r : ℝ)
  (rel : Λ → List G)

def relBudget (l : Λ) :=
  2 * ((rel l).length:ℝ)^2 * r + 8 * t.Q (word U (rel l) - 1)

def relOK (l : Λ) (a : α) := decide (permWord π (rel l) a = a)

/-- Uniform relator control on every eligible positive-weight piece,
in ordinary counting probabilities, from the original matrix errors. -/
theorem filter_relators (hc : Completed E t piece U π r)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (R : ℝ) (hR : 0 ≤ R)
    (ratio : ∀ a b, piece a = piece b → t.τ (E.p a) ≤ R * t.τ (E.p b))
    (bad : Finset I) (hbad : (∑ i ∈ bad, t.τ (P.p i)) ≤ 1 / 16) :
    ∃ B : Finset I, bad ⊆ B ∧ (∑ i ∈ B, t.τ (P.p i)) ≤ 1 / 8 ∧
      ∀ i ∉ B, 0 < t.τ (P.p i) → ∀ l, failure (fiber piece i) (relOK π rel l) ≤
        R * (16 * ∑ k, relBudget t U r rel k) := by
  let f l := Extract.conditional E P t piece (relOK π rel l)
  have hf (l i) : 0 ≤ f l i := (Extract.conditional_facts E P t piece hle _ i).1
  have hm (l) : (∑ i, t.τ (P.p i) * f l i) ≤ relBudget t U r rel l := by
    unfold f
    rw [Extract.weighted_total E P t piece hle (fun _ => relOK π rel l)]
    simp only [relOK, decide_eq_true_eq]
    exact relator_mass E t piece U π r hc (rel l)
  obtain ⟨B,hsub,hB,hout⟩ := filter_bad (fun i => t.τ (P.p i)) (Extract.trace_nonneg P t)
    bad hbad f hf (relBudget t U r rel) hm
  refine ⟨B, hsub, hB, fun i hi hp l => ?_⟩
  exact (transfer_counting piece E P t hle R ratio i hp _).1.trans
    (mul_le_mul_of_nonneg_left (hout i hi hp l) hR)


end Sec7.Counting

namespace Sec7.Counting
open TestBridge Finset

variable {α I A G : Type*} [Fintype α] [DecidableEq I] (piece : α → I)

lemma nonempty_fiber [Fintype I] [Ring A] [StarRing A]
    (E : Resolution α A) (P : Resolution I A) (t : Tr A)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a) (i : I) (hp : 0 < t.τ (P.p i)) :
    (fiber piece i).Nonempty := by
  have hn : 0 < ∑ a ∈ fiber piece i, t.τ (E.p a) := by
    rw [show (∑ a ∈ fiber piece i, t.τ (E.p a)) = t.τ (P.p i) from
      Extract.piece_trace E P t piece hle i]
    exact hp
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hn
  exact lt_irrefl _ hn

variable (π : G → Equiv.Perm α) (inside : ∀ g a, piece (π g a) = piece a)

/-- Every generator acts on the actual finite subtype, including its inverse. -/
def restrictPerm (h : ∀ g a, piece (π g a) = piece a) (i : I) (g : G) :
    Equiv.Perm ↥(fiber piece i) where
  toFun a := ⟨π g a.val, (mem_fiber piece _ i).mpr
    ((h g a.val).trans ((mem_fiber piece _ i).mp a.property))⟩
  invFun a := ⟨(π g).symm a.val, (mem_fiber piece _ i).mpr (by
    have hx := (mem_fiber piece _ i).mp a.property
    simpa using (h g ((π g).symm a.val)).symm.trans
      (show piece (π g ((π g).symm a.val)) = i by simpa using hx))⟩
  left_inv a := Subtype.ext ((π g).symm_apply_apply a.val)
  right_inv a := Subtype.ext ((π g).apply_symm_apply a.val)

lemma restrict_word (i : I) (w : List G) (a : ↥(fiber piece i)) :
    (permWord (restrictPerm piece π inside i) w a).val = permWord π w a.val := by
  induction w with
  | nil => rfl
  | cons g w ih => exact congrArg (π g) ih

end Sec7.Counting
