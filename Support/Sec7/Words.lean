import Support.Sec7.Central

/-! Telescoping and simultaneous leakage for unrelated words on every piece.
Use a symmetric alphabet, with formal inverse letters evaluated by adjoints. -/
noncomputable section
open Finset
namespace Sec7
variable {A ι S J : Type*} [Ring A] [StarRing A]

lemma Un.mul {a b : A} (ha : Un a) (hb : Un b) : Un (a*b) := by
  constructor
  · rw [star_mul, mul_assoc, ← mul_assoc (star a), ha.left, one_mul, hb.left]
  · rw [star_mul, mul_assoc, ← mul_assoc b, hb.right, one_mul, ha.right]

def word (g : S → A) (w : List S) := (w.map g).prod
omit [StarRing A] in
@[simp] lemma nil_word (g : S → A) : word g [] = 1 := rfl
omit [StarRing A] in
@[simp] lemma cons_word (g : S → A) (a : S) (w : List S) :
    word g (a::w) = g a * word g w := by simp [word]
lemma word_un (g : S → A) (hg : ∀ s, Un (g s)) (w : List S) : Un (word g w) := by
  induction w with
  | nil => constructor <;> simp
  | cons a w ih => rw [cons_word]; exact (hg a).mul ih

variable [Fintype S] (t : Tr A) (g : S → A)

def cost (x : A) := ∑ s, t.Q (bracket x (g s))
lemma cost_nn (x : A) : 0 ≤ cost t g x := sum_nonneg fun _ _ => t.nn _

theorem telescope (hg : ∀ s, Un (g s)) (x : A) (w : List S) :
    t.Q (bracket x (word g w)) ≤ (w.length:ℝ)^2 * cost t g x := by
  have hsingle (s : S) : t.Q (bracket x (g s)) ≤ cost t g x :=
    single_le_sum (f := fun i => t.Q (bracket x (g i))) (fun i _ => t.nn _) (mem_univ s)
  induction w with
  | nil => simp [bracket]
  | cons s w ih =>
    by_cases hw : w = []
    · subst w; simpa using hsingle s
    have hk : (0:ℝ) < w.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hw)
    have hsplit : bracket x (word g (s::w)) =
        bracket x (g s) * word g w + g s * bracket x (word g w) := by
      rw [cons_word]; unfold bracket; noncomm_ring
    rw [hsplit, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_left _ hk
    refine (t.weighted _ _ w.length).trans ?_
    rw [t.un_right (word_un g hg w), t.un_left (hg s)]
    calc
      _ ≤ ((w.length:ℝ)+1) * ((w.length:ℝ) * cost t g x + (w.length:ℝ)^2 * cost t g x) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hsingle s) hk.le) ih)
          (add_nonneg hk.le zero_le_one)
      _ = _ := by ring

lemma telescope_le (hg : ∀ s, Un (g s)) (x : A) (w : List S) (l : ℕ) (hl : w.length ≤ l) :
    t.Q (bracket x (word g w)) ≤ (l:ℝ)^2 * cost t g x :=
  (telescope t g hg x w).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) _) (cost_nn t g x))

lemma move (p q u : A) (hu : Un u) :
    t.Q (bracket p u) ≤ 8 * t.Q (p-q) + 2 * t.Q (bracket q u) := by
  have h : bracket p u = ((p-q)*u - u*(p-q)) + bracket q u := by
    unfold bracket; noncomm_ring
  rw [h]
  refine (t.plus _ _).trans ?_
  have hm := t.minus ((p-q)*u) (u*(p-q))
  rw [t.un_right hu, t.un_left hu] at hm
  linarith only [hm]

variable [Fintype ι] [Fintype J]

/-- Equation (leak). The length factor only multiplies the post-smoothing error. -/
theorem leakage (hg : ∀ s, Un (g s)) (p q : ι → A) (w : ι → List S)
    (l : ℕ) (hl : ∀ i, (w i).length ≤ l) :
    ∑ i, t.Q (bracket (p i) (word g (w i))) ≤
      8 * ∑ i, t.Q (p i - q i) + 2 * (l:ℝ)^2 * ∑ i, cost t g (q i) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => (move t _ (q i) _ (word_un g hg _)).trans ?_
  rw [mul_assoc (2:ℝ)]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (telescope_le t g hg _ _ l (hl i)) (by norm_num))

theorem smoothed_central (P : Resolution ι A) (hg : ∀ s, Un (g s))
    (x y : A) (hy : ∀ i, y * P.p i = P.p i * y)
    (w : J → List S) (pick : ι → J) (l : ℕ) (hl : ∀ j, (w j).length ≤ l) :
    t.Q (bracket x (P.block fun i => word g (w (pick i)))) ≤
      32 * t.Q (x-y) + 2 * (Fintype.card J:ℝ) * (l:ℝ)^2 * cost t g x := by
  refine (P.central t x (fun j => word g (w j)) pick (fun j => word_un g hg _)).trans ?_
  have ht : ∑ j, t.Q (bracket x (word g (w j))) ≤ ∑ _ : J, (l:ℝ)^2 * cost t g x :=
    sum_le_sum fun j _ => telescope_le t g hg _ _ _ (hl j)
  simp only [sum_const, card_univ, nsmul_eq_mul] at ht
  linarith only [P.proj_cost t x y hy, ht]
end Sec7
