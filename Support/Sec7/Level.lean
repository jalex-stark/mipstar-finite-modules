import Support.Sec7.Peel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite level sets for the cut-improvement hypothesis in Section 7

The primitive at t is the weighted variation of the function clipped from above
at t. Between two consecutive values its increment is the length of the interval
times the cut at the left endpoint. Splitting at any interior value proves the
coarea estimate without integration, including ties and directed arc weights.
-/

noncomputable section
open Finset
namespace Sec7.Level

open Sec7.Peel

variable {A : Type*} [Fintype A]

def above (f : A → ℝ) (t : ℝ) : Finset A :=
  univ.filter fun x => t < f x

def variation (w : A → A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * |f x - f y|

private def primitive (w : A → A → ℝ) (f : A → ℝ) (t : ℝ) : ℝ :=
  variation w fun x => min (f x) t

private theorem clip (x y b : ℝ) : |min x b - min y b| ≤ |x - y| := by
  rcases le_total x b with hx|hx <;> rcases le_total y b with hy|hy
  · rw [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith only [hy]
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith only [hx]
  · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]
    exact abs_nonneg _

private theorem arcIncrement (x y w a b : ℝ) (hab : a < b)
    (hx : x ≤ a ∨ b ≤ x) (hy : y ≤ a ∨ b ≤ y) :
    w * |min x b - min y b| - w * |min x a - min y a| =
      (if (a < x ∧ ¬a < y) ∨ (¬a < x ∧ a < y) then w else 0) * (b - a) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · simp [min_eq_left hx, min_eq_left hy, min_eq_left (hx.trans hab.le),
      min_eq_left (hy.trans hab.le), not_lt.mpr hx, not_lt.mpr hy]
  · rw [min_eq_left (hx.trans hab.le), min_eq_right hy, min_eq_left hx,
      min_eq_right (hab.le.trans hy), abs_of_nonpos (sub_nonpos.mpr (hx.trans hab.le)),
      abs_of_nonpos (sub_nonpos.mpr hx),
      if_pos (Or.inr ⟨not_lt.mpr hx, hab.trans_le hy⟩)]
    linarith
  · rw [min_eq_right hx, min_eq_left (hy.trans hab.le), min_eq_right (hab.le.trans hx),
      min_eq_left hy, abs_of_nonneg (sub_nonneg.mpr (hy.trans hab.le)),
      abs_of_nonneg (sub_nonneg.mpr hy),
      if_pos (Or.inl ⟨hab.trans_le hx, not_lt.mpr hy⟩)]
    linarith
  · simp [min_eq_right hx, min_eq_right hy, min_eq_right (hab.le.trans hx),
      min_eq_right (hab.le.trans hy), hab.trans_le hx, hab.trans_le hy]

variable [DecidableEq A]

private theorem gap (w : A → A → ℝ) (f : A → ℝ) (a b : ℝ) (hab : a < b)
    (noInterior : ∀ x, f x ≤ a ∨ b ≤ f x) :
    primitive w f b - primitive w f a = cut w (above f a) * (b - a) := by
  simp only [primitive, variation, cut, above, mem_filter, mem_univ, true_and,
    ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact arcIncrement (f x) (f y) (w x y) a b hab (noInterior x) (noInterior y)

/-- If every threshold costs strictly more than k, the primitive increases
strictly faster than k. R contains every vertex whose value is interior. -/
private theorem strictGrowth (w : A → A → ℝ) (f : A → ℝ) (k : ℝ)
    (R : Finset A) (a b : ℝ) (hab : a < b)
    (cover : ∀ x, a < f x → f x < b → x ∈ R)
    (bad : ∀ t, a ≤ t → t < b → k < cut w (above f t)) :
    k * (b - a) < primitive w f b - primitive w f a := by
  induction R using Finset.strongInductionOn generalizing a b with
  | _ R ih =>
    by_cases inside : ∃ x, a < f x ∧ f x < b
    · obtain ⟨x, hax, hxb⟩ := inside
      have hl := erase_ssubset (cover x hax hxb)
      have left := ih (R.erase x) hl a (f x) hax
        (fun y hay hyx => mem_erase.mpr
          ⟨ne_of_apply_ne f hyx.ne, cover y hay (hyx.trans hxb)⟩)
        (fun t hat htx => bad t hat (htx.trans hxb))
      have right := ih (R.erase x) hl (f x) b hxb
        (fun y hxy hyb => mem_erase.mpr
          ⟨ne_of_apply_ne f hxy.ne', cover y (hax.trans hxy) hyb⟩)
        (fun t hxt htb => bad t (hax.le.trans hxt) htb)
      linarith only [left, right]
    · have hgap : ∀ x, f x ≤ a ∨ b ≤ f x := by
        intro x
        by_cases h : a < f x
        · exact Or.inr (le_of_not_gt fun hx => inside ⟨x, h, hx⟩)
        · exact Or.inl (le_of_not_gt h)
      rw [gap w f a b hab hgap]
      exact mul_lt_mul_of_pos_right (bad a le_rfl hab) (sub_pos.mpr hab)

/-- A level in [a,b) has cut cost at most the total variation divided by b-a. -/
theorem coarea (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y) (f : A → ℝ)
    (a b : ℝ) (hab : a < b) :
    ∃ t, a ≤ t ∧ t < b ∧ cut w (above f t) * (b - a) ≤ variation w f := by
  by_contra! h
  have low := strictGrowth w f (variation w f / (b - a)) univ a b hab
    (fun x _ _ => mem_univ x)
    (fun t ha hb => (div_lt_iff₀ (sub_pos.mpr hab)).mpr (h t ha hb))
  rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at low
  have hn : 0 ≤ primitive w f a :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hw x y) (abs_nonneg _)
  have hu : primitive w f b ≤ variation w f :=
    sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (clip (f x) (f y) b) (hw x y)
  exact (lt_irrefl _) (low.trans_le ((sub_le_self _ hn).trans hu))

def sqError (g : A → ℝ) (T : Finset A) : ℝ :=
  ∑ x, (g x - (if x ∈ T then 1 else 0)) ^ 2

private theorem mismatch (z t : ℝ) (ht : 1/4 ≤ t) (ht' : t < 1/2)
    (p : Prop) [Decidable p] :
    ((if t < z^2 ∧ ¬p then 1 else 0) + (if p ∧ ¬t < z^2 then 1 else 0) : ℝ)
      ≤ 16 * (z - (if p then 1 else 0)) ^ 2 := by
  by_cases hz : t < z^2 <;> by_cases hp : p
  · simp only [hp, hz, not_true_eq_false, and_false, if_false, if_true, zero_add]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  · simp [hp, hz]
    linarith only [ht, hz]
  · simp [hp, hz]
    linarith only [le_of_not_gt hz, ht', sq_nonneg (z - 2/3)]
  · simp only [hp, hz, false_and, if_false, zero_add]
    exact mul_nonneg (by norm_num) (sq_nonneg _)

private theorem realCard (S : Finset A) :
    (S.card : ℝ) = ∑ x, if x ∈ S then (1 : ℝ) else 0 := by
  have e : univ.filter (fun x => x ∈ S) = S := by ext; simp
  rw [← sum_filter, e]
  simp

/-- Every level in the chosen interval preserves the required cardinality bound. -/
theorem close (g : A → ℝ) (T : Finset A) (t : ℝ) (ht : 1/4 ≤ t) (ht' : t < 1/2)
    (he : 64 * sqError g T ≤ T.card) :
    let U := above (fun x => g x ^ 2) t
    4 * ((U \ T).card + (T \ U).card) ≤ T.card := by
  let U := above (fun x => g x ^ 2) t
  have hc : ((U \ T).card : ℝ) + ((T \ U).card : ℝ) ≤ 16 * sqError g T := by
    rw [realCard, realCard, ← sum_add_distrib, sqError, mul_sum]
    apply sum_le_sum
    intro x _
    simp only [U, above, mem_sdiff, mem_filter, mem_univ, true_and]
    exact mismatch (g x) t ht ht' (x ∈ T)
  have hh : (4 : ℝ) * (((U \ T).card : ℝ) + ((T \ U).card : ℝ)) ≤ T.card := by
    linarith only [he, hc]
  exact_mod_cast hh

/-- The two analytic estimates imply the exact cut improvement used by peeling.
The argument uses squares and allows arbitrary real g. -/
theorem threshold (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y) (g : A → ℝ)
    (T : Finset A) (α : ℝ) (he : 64 * sqError g T ≤ T.card)
    (hv : 4 * variation w (fun x => g x ^ 2) ≤ α * (T.card : ℝ)) :
    ∃ t : ℝ, 1/4 ≤ t ∧ t < 1/2 ∧
      let U := above (fun x => g x ^ 2) t
      4 * ((U \ T).card + (T \ U).card) ≤ T.card ∧ cut w U ≤ α * (T.card : ℝ) := by
  obtain ⟨t, ht, ht', hcut⟩ :=
    coarea w hw (fun x => g x ^ 2) (1/4) (1/2) (by norm_num)
  refine ⟨t, ht, ht', close g T t ht ht' he, ?_⟩
  linarith only [hcut, hv]

/-- The interface to the abstract partition theorem of Sec7.Peel. -/
theorem improves (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (X : Finset A) (h α : ℝ)
    (control : ∀ T ⊆ X, T.Nonempty → cut w T < h * (T.card : ℝ) →
      ∃ g : A → ℝ, 64 * sqError g T ≤ T.card ∧
        4 * variation w (fun x => g x ^ 2) ≤ α * (T.card : ℝ)) :
    Improves (cut w) h α X := by
  intro T hT hn hb
  obtain ⟨g, he, hv⟩ := control T hT hn hb
  obtain ⟨t, _, _, ht⟩ := threshold w hw g T α he hv
  exact ⟨above (fun x => g x ^ 2) t, ht⟩


end Sec7.Level
