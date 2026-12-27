import Support.Sign
import Mathlib.Algebra.BigOperators.Field

/-!
# Pointwise correction of sign tables

The decoder depends only on the character table and input values. A good
table has a unique nearby multiplicative sign table. More generally, two
good tables agreeing on a character kernel have corrections agreeing there.
The translation argument below works on the full label set, with no choice
of a measure or coordinates on the hyperplane.
-/

noncomputable section
namespace Sec4.Decode
open Finset Sign

variable {V L : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L]

def e (a : V → ℝ) : ℝ := (∑ x, ∑ y, errors a x y) / size V ^ 2

def dist (a b : V → ℝ) : ℝ := (∑ x, miss (a x) (b x)) / size V

def bad (a : V → ℝ) : ℝ := if 1 / 16 ≤ e a then 1 else 0

structure Characters (c : L → V → ℝ) : Prop where
  ortho : Sign.ortho c
  sq : ∀ t x, c t x ^ 2 = 1
  add : ∀ t x y, c t (x+y) = c t x * c t y

/-- The all-positive table is the zero bit table. The second fallback
only concerns inputs outside the sign-table hypotheses. -/
def corrected (c : L → V → ℝ) (a : V → ℝ) : V → ℝ := by
  classical
  exact if e a < 1 / 16 then
    if h : ∃ t, dist a (c t) ≤ e a then c h.choose else fun _ => 1
  else fun _ => 1

omit [DecidableEq V] in
lemma size_pos (V : Type) [AddCommGroup V] [Fintype V] : 0 < size V :=
  Nat.cast_pos.mpr Fintype.card_pos

omit [DecidableEq V] in
lemma e_nonneg (a : V → ℝ) : 0 ≤ e a := by
  refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => ?_) (sq_nonneg _)
  unfold errors
  split <;> norm_num

lemma miss_nonneg (u v : ℝ) : 0 ≤ miss u v := by
  unfold miss; split <;> norm_num

lemma miss_eq (u v : ℝ) (h : miss u v < 1) : u = v := by
  by_contra hh
  simp [miss, hh] at h

omit [DecidableEq V] in
lemma dist_le_one (a b : V → ℝ) : dist a b ≤ 1 := by
  rw [dist, div_le_iff₀ (size_pos V), one_mul]
  calc
    _ ≤ ∑ _ : V, (1 : ℝ) := sum_le_sum fun x _ => by unfold miss; split <;> norm_num
    _ = _ := by simp [size]

omit [DecidableEq V] in
lemma bad_nonneg (a : V → ℝ) : 0 ≤ bad a := by
  unfold bad; split <;> norm_num

omit [DecidableEq V] in
lemma bad_bound (a : V → ℝ) : bad a ≤ 256 * e a ^ 2 := by
  unfold bad
  split
  · rename_i h
    nlinarith [sq_nonneg (e a - 1 / 16)]
  · exact mul_nonneg (by norm_num) (sq_nonneg _)

variable (c : L → V → ℝ)

omit [DecidableEq V] [Nonempty L] in
lemma corrected_bad (a : V → ℝ) (h : 1 / 16 ≤ e a) :
    corrected c a = fun _ => 1 := by
  rw [corrected, if_neg (not_lt.mpr h)]

omit [Nonempty L] in
lemma corrected_sq (hc : Characters c) (a : V → ℝ) (x : V) :
    corrected c a x ^ 2 = 1 := by
  unfold corrected
  split
  · split
    · exact hc.sq _ _
    · norm_num
  · norm_num

omit [Nonempty L] in
lemma corrected_add (hc : Characters c) (a : V → ℝ) (x y : V) :
    corrected c a (x+y) = corrected c a x * corrected c a y := by
  unfold corrected
  split
  · split
    · exact hc.add _ _ _
    · norm_num
  · norm_num

omit [Nonempty L] in
lemma corrected_zero (hc : Characters c) (a : V → ℝ) : corrected c a 0 = 1 := by
  have h := corrected_add c hc a 0 0
  rw [zero_add, ← sq, corrected_sq c hc] at h
  exact h

lemma exists_near (hc : Characters c) (a : V → ℝ) (ha : ∀ x, a x ^ 2 = 1) :
    ∃ t, dist a (c t) ≤ e a := by
  obtain ⟨t, ht⟩ := Sign.correct hc.ortho hc.sq hc.add a ha
  refine ⟨t, ?_⟩
  rw [dist, e, sq, ← div_div, div_le_div_iff_of_pos_right (size_pos V),
    le_div_iff₀ (size_pos V), mul_comm]
  exact ht

lemma good_distance (hc : Characters c) (a : V → ℝ) (ha : ∀ x, a x ^ 2 = 1)
    (hg : e a < 1 / 16) : dist a (corrected c a) ≤ e a := by
  have h := exists_near c hc a ha
  rw [corrected, if_pos hg, dif_pos h]
  exact h.choose_spec

theorem distance (hc : Characters c) (a : V → ℝ) (ha : ∀ x, a x ^ 2 = 1) :
    dist a (corrected c a) ≤ e a + bad a := by
  by_cases hg : e a < 1 / 16
  · exact (good_distance c hc a ha hg).trans (le_add_of_nonneg_right (bad_nonneg _))
  · rw [bad, if_pos (le_of_not_gt hg)]
    exact (dist_le_one _ _).trans (le_add_of_nonneg_left (e_nonneg _))

omit [DecidableEq V] in
/-- At least half of the labels are in the kernel, including when the
character is trivial. -/
lemma kernel_mass (p : V → ℝ) (hp : ∀ x, p x ^ 2 = 1)
    (hadd : ∀ x y, p (x+y) = p x * p y) :
    size V ≤ 2 * ∑ x, if p x = 1 then (1 : ℝ) else 0 := by
  by_cases h : ∀ x, p x = 1
  · simp only [h, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one]
    unfold size
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have neg (x : V) (hh : p x ≠ 1) : p x = -1 := by
    have hz : (p x - 1) * (p x + 1) = 0 := by nlinarith [hp x]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hh))
  let m x := if p x = 1 then (1 : ℝ) else 0
  have hs : (∑ x, m (x+y)) = ∑ x, m x := Equiv.sum_comp (Equiv.addRight y) m
  calc
    _ = ∑ _ : V, (1:ℝ) := by simp [size]
    _ ≤ ∑ x, (m x + m (x+y)) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : p x = 1
      · simp only [m, hx, ↓reduceIte]
        split <;> norm_num
      · norm_num [m, hadd, neg x hx, neg y hy]
    _ = 2 * ∑ x, m x := by rw [sum_add_distrib, hs, two_mul]

omit [DecidableEq V] in
/-- A discrepancy at z in the kernel forces at least one mistake among
the two tables at x or x+z for every x in the kernel. -/
theorem local_uniqueness (p : V → ℝ) (hp : ∀ x, p x ^ 2 = 1)
    (hpadd : ∀ x y, p (x+y) = p x * p y)
    (a b f g : V → ℝ) (hf : ∀ x, f x ^ 2 = 1)
    (hfadd : ∀ x y, f (x+y) = f x * f y)
    (hgadd : ∀ x y, g (x+y) = g x * g y)
    (near : dist a f + dist b g < 1 / 4)
    (same : ∀ x, p x = 1 → a x = b x) (z : V) (hz : p z = 1) :
    f z = g z := by
  by_contra hh
  let m x := miss (a x) (f x) + miss (b x) (g x)
  have hn (x) : 0 ≤ m x := add_nonneg (miss_nonneg _ _) (miss_nonneg _ _)
  have hmatch (x : V) (hx : p x = 1) (h : m x < 1) : f x = g x := by
    have h₁ := miss_eq (a x) (f x) (by unfold m at h; linarith [miss_nonneg (b x) (g x)])
    have h₂ := miss_eq (b x) (g x) (by unfold m at h; linarith [miss_nonneg (a x) (f x)])
    exact h₁.symm.trans ((same x hx).trans h₂)
  have point (x : V) : (if p x = 1 then (1:ℝ) else 0) ≤ m x + m (x+z) := by
    split
    · rename_i hx
      by_contra! hsmall
      have hxz : p (x+z) = 1 := by rw [hpadd, hx, hz, one_mul]
      have h₁ := hmatch x hx (by linarith [hn (x+z)])
      have h₂ := hmatch (x+z) hxz (by linarith [hn x])
      rw [hfadd, hgadd, ← h₁] at h₂
      have hne : f x ≠ 0 := by
        intro he
        have := hf x
        simp [he] at this
      exact hh (mul_left_cancel₀ hne h₂)
    · exact add_nonneg (hn x) (hn _)
  have hs : (∑ x, m (x+z)) = ∑ x, m x := Equiv.sum_comp (Equiv.addRight z) m
  have htot := sum_le_sum (s := univ) fun x _ => point x
  rw [sum_add_distrib, hs] at htot
  have low := kernel_mass p hp hpadd
  rw [dist, dist, ← add_div, ← sum_add_distrib, div_lt_iff₀ (size_pos V)] at near
  change (∑ x, m x) < 1 / 4 * size V at near
  linarith only [near, low, htot]

/-- Kernel compatibility uses only agreement of the old tables on that
kernel. In particular the two chosen characters need not coincide globally. -/
theorem hyperplane (hc : Characters c) (a b : V → ℝ)
    (ha : ∀ x, a x ^ 2 = 1) (hb : ∀ x, b x ^ 2 = 1)
    (hga : e a < 1 / 16) (hgb : e b < 1 / 16)
    (t : L) (hagree : ∀ x, c t x = 1 → a x = b x) (z : V) (hz : c t z = 1) :
    corrected c a z = corrected c b z := by
  refine local_uniqueness (c t) (hc.sq t) (hc.add t) a b _ _
    (corrected_sq c hc a) (corrected_add c hc a) (corrected_add c hc b)
    ?_ hagree z hz
  linarith only [good_distance c hc a ha hga, good_distance c hc b hb hgb, hga, hgb]

/-- The good decoder is unique among all nearby multiplicative tables.
We need no enumeration of characters under changes of coordinates. -/
theorem unique (hc : Characters c) (a : V → ℝ) (ha : ∀ x, a x ^ 2 = 1)
    (hg : e a < 1 / 16) (f : V → ℝ) (hadd : ∀ x y, f (x+y) = f x * f y)
    (hclose : dist a f ≤ e a) : corrected c a = f := by
  funext z
  refine local_uniqueness (fun _ => 1) (by simp) (by simp) a a _ _
    (corrected_sq c hc a) (corrected_add c hc a) hadd ?_ (by simp) z rfl
  linarith only [good_distance c hc a ha hg, hg, hclose]

omit [DecidableEq V] in
theorem e_pullback (a : V → ℝ) (g : V ≃+ V) :
    e (fun x => a (g x)) = e a := by
  unfold e
  congr 1
  apply Fintype.sum_equiv g.toEquiv
  intro x
  apply Fintype.sum_equiv g.toEquiv
  intro y
  simp only [errors, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, map_add]

omit [DecidableEq V] [AddCommGroup V] in
lemma dist_pullback (a b : V → ℝ) (g : V ≃ V) :
    dist (fun x => a (g x)) (fun x => b (g x)) = dist a b := by
  unfold dist
  rw [Equiv.sum_comp g (fun x => miss (a x) (b x))]

theorem equivariant (hc : Characters c) (a : V → ℝ) (ha : ∀ x, a x ^ 2 = 1)
    (g : V ≃+ V) : corrected c (fun x => a (g x)) = fun x => corrected c a (g x) := by
  by_cases h : e a < 1 / 16
  · apply unique c hc _ (fun x => ha (g x)) (by rw [e_pullback]; exact h)
    · intro x y
      rw [map_add, corrected_add c hc]
    · rw [e_pullback]
      exact (dist_pullback a (corrected c a) g.toEquiv).le.trans (good_distance c hc a ha h)
  · rw [corrected_bad c _ (by rw [e_pullback]; exact le_of_not_gt h),
        corrected_bad c a (le_of_not_gt h)]

/-- Pointwise motion on a fixed label is charged only to bad endpoints. -/
theorem motion (hc : Characters c) (a b : V → ℝ) (ha : ∀ x, a x ^ 2 = 1)
    (hb : ∀ x, b x ^ 2 = 1) (t : L)
    (hagree : ∀ x, c t x = 1 → a x = b x) (z : V) (hz : c t z = 1) :
    miss (corrected c a z) (corrected c b z) ≤ bad a + bad b := by
  have hmiss : miss (corrected c a z) (corrected c b z) ≤ 1 := by
    unfold miss; split <;> norm_num
  by_cases hga : e a < 1 / 16
  · by_cases hgb : e b < 1 / 16
    · rw [hyperplane c hc a b ha hb hga hgb t hagree z hz]
      simpa only [miss, if_pos rfl] using add_nonneg (bad_nonneg a) (bad_nonneg b)
    · have h : bad b = 1 := if_pos (le_of_not_gt hgb)
      linarith only [h, hmiss, bad_nonneg a]
  · have h : bad a = 1 := if_pos (le_of_not_gt hga)
    linarith only [h, hmiss, bad_nonneg b]

section Weighted
variable {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (a : Ω → V → ℝ)

omit [DecidableEq V] in
theorem weighted_bad (hμ : ∀ i, 0 ≤ μ i) :
    (∑ i, μ i * bad (a i)) ≤ 256 * ∑ i, μ i * e (a i)^2 := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bad_bound _) (hμ i)

theorem weighted_distance (hc : Characters c) (hμ : ∀ i, 0 ≤ μ i)
    (ha : ∀ i x, a i x ^ 2 = 1) :
    (∑ i, μ i * dist (a i) (corrected c (a i))) ≤
      (∑ i, μ i * e (a i)) + ∑ i, μ i * bad (a i) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (distance c hc _ (ha i)) (hμ i)

theorem mean_label_distance (hc : Characters c) (hμ : ∀ i, 0 ≤ μ i)
    (ha : ∀ i x, a i x ^ 2 = 1) :
    (∑ x, ∑ i, μ i * miss (a i x) (corrected c (a i) x)) / size V ≤
      (∑ i, μ i * e (a i)) + ∑ i, μ i * bad (a i) := by
  rw [sum_comm]
  simpa only [dist, ← mul_div_assoc, mul_sum, ← sum_div] using
    weighted_distance c μ a hc hμ ha

/-- The weighted bad mass bounds all fixed-label motions. The law may
have zero-weight states and need not be normalized. -/
theorem weighted_motion (hc : Characters c) (hμ : ∀ i, 0 ≤ μ i)
    (ha : ∀ i x, a i x ^ 2 = 1) (g : Equiv.Perm Ω) (hg : ∀ i, μ (g i) = μ i)
    (t : L) (hagree : ∀ i x, c t x = 1 → a (g i) x = a i x)
    (z : V) (hz : c t z = 1) :
    (∑ i, μ i * miss (corrected c (a (g i)) z) (corrected c (a i) z)) ≤
      2 * ∑ i, μ i * bad (a i) := by
  have hsum : (∑ i, μ i * bad (a (g i))) = ∑ i, μ i * bad (a i) := by
    simpa only [hg] using Equiv.sum_comp g (fun i => μ i * bad (a i))
  refine le_trans (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (motion c hc _ _ (ha (g i)) (ha i) t (hagree i) z hz) (hμ i)) ?_
  simp only [mul_add, sum_add_distrib, hsum, two_mul, le_refl]

end Weighted


end Sec4.Decode
