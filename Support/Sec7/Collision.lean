import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted collision identity for the central signs in Section 7

For an overlap array p(a,b), the squared distance from the transported
sign to a scalar y(b) on each target atom is the weighted sum of the
squared differences. We compute its minimum and average that minimum
over every Boolean sign table. The two bounds in 'matchingInputs' have
the form required by 'Sec7.Matching.mutualMatching' after unfolding
'Sec7.Matching.collision'. No total-mass normalization is needed.
-/

noncomputable section
open Finset

namespace Sec7.Collision

variable {A B : Type*}

/-- Uniform average on a nonempty finite set, used below on full sign cubes. -/
def avg [Fintype A] (f : A → ℝ) : ℝ := (∑ i, f i) / Fintype.card A

private theorem avg_const [Fintype A] [Nonempty A] (c : ℝ) :
    avg (fun _ : A => c) = c := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact (div_eq_iff hc).mpr (mul_comm _ _)

private theorem avg_le [Fintype A] [Nonempty A] (f : A → ℝ) (c : ℝ)
    (h : ∀ i, f i ≤ c) : avg f ≤ c := by
  calc
    _ ≤ avg (fun _ : A => c) := div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)
    _ = _ := avg_const _

private theorem avg_sum [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  unfold avg
  rw [sum_comm, sum_div]

private theorem avg_sub [Fintype A] (f g : A → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  unfold avg
  rw [sum_sub_distrib, sub_div]

private theorem avg_mul [Fintype A] (c : ℝ) (f : A → ℝ) :
    avg (fun i => c * f i) = c * avg f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

/-- The independent signs are represented by all functions to Bool. -/
def sign (s : A → Bool) (a : A) : ℝ := if s a then 1 else -1

@[simp] theorem sign_sq (s : A → Bool) (a : A) : sign s a ^ 2 = 1 := by
  unfold sign
  split <;> ring

section Signs

variable [DecidableEq A]

private def flip (a : A) (s : A → Bool) (i : A) : Bool :=
  if i = a then !(s i) else s i

private theorem flip_involutive (a : A) : Function.Involutive (flip a) := by
  intro s
  funext i
  by_cases h : i = a <;> simp [flip, h]

variable [Fintype A]

/-- Flipping just the first coordinate cancels each off-diagonal moment. -/
theorem sign_moment (a b : A) :
    avg (fun s : A → Bool => sign s a * sign s b) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp only [← sq, sign_sq, avg_const, if_true]
  rw [if_neg h]
  let f := fun s : A → Bool => sign s a * sign s b
  have hf (s : A → Bool) : f (flip a s) = -f s := by
    have ha : sign (flip a s) a = -sign s a := by
      cases hs : s a <;> simp [sign, flip, hs]
    have hb : sign (flip a s) b = sign s b := by simp [sign, flip, Ne.symm h]
    dsimp only [f]
    rw [ha, hb, neg_mul]
  have ht := (flip_involutive a).bijective.sum_comp f
  simp only [hf, sum_neg_distrib] at ht
  have hsum : ∑ s, f s = 0 := by linarith only [ht]
  change (∑ s, f s) / _ = 0
  rw [hsum, zero_div]

/-- The second moment of any scalar signed sum. -/
theorem signed_sum_sq (c : A → ℝ) :
    avg (fun s : A → Bool => (∑ a, c a * sign s a) ^ 2) = ∑ a, c a ^ 2 := by
  have expand (s : A → Bool) :
      (∑ a, c a * sign s a) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (sign s i * sign s j) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [expand, avg_sum, avg_mul, sign_moment]
  simp [mul_ite, sq]

/-- The relator test also reads the moved weight exactly from signed sums.
The formula holds even when the map is not bijective. -/
theorem moved_weight (w : A → ℝ) (g : A → A) :
    avg (fun s : A → Bool => ∑ a, w a * (sign s (g a) - sign s a) ^ 2) =
      2 * ∑ a, if g a = a then 0 else w a := by
  rw [avg_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have expand (s : A → Bool) :
      (sign s (g a) - sign s a) ^ 2 = 2 - 2 * (sign s (g a) * sign s a) := by
    rw [sub_sq, sign_sq, sign_sq]
    ring
  simp only [expand, avg_mul, avg_sub, avg_const, sign_moment]
  by_cases h : g a = a <;> simp [h]
  ring

end Signs

variable [Fintype A]

/-- Conditional mean over the source indices of one target atom. -/
def mean (w : ℝ) (p : A → ℝ) (s : A → Bool) : ℝ :=
  ∑ a, p a / w * sign s a

def loss (p : A → ℝ) (s : A → Bool) (y : ℝ) : ℝ :=
  ∑ a, p a * (sign s a - y) ^ 2

/-- Completing the square also proves optimality against arbitrary scalar choices. -/
theorem variance (w : ℝ) (p : A → ℝ) (s : A → Bool) (y : ℝ)
    (hw : 0 < w) (hp : ∑ a, p a = w) :
    loss p s y = w * (1 - mean w p s ^ 2) + w * (y - mean w p s) ^ 2 := by
  have hm : ∑ a, p a * sign s a = w * mean w p s := by
    unfold mean
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [← mul_assoc, mul_div_cancel₀ _ hw.ne']
  have expand (a : A) : p a * (sign s a - y) ^ 2 =
      p a * (1 + y ^ 2) - (p a * sign s a) * (2 * y) := by
    rw [sub_sq, sign_sq]
    ring
  simp only [loss, expand, sum_sub_distrib, ← sum_mul, hp, hm]
  ring

variable [Fintype B]

/-- Scalar squared distance for an overlap matrix and target-atom values. -/
def distanceSq (p : A → B → ℝ) (s : A → Bool) (y : B → ℝ) : ℝ :=
  ∑ b, loss (fun a => p a b) s (y b)

def project (p : A → B → ℝ) (v : B → ℝ) (s : A → Bool) (b : B) : ℝ :=
  mean (v b) (fun a => p a b) s

theorem project_minimizes (p : A → B → ℝ) (v : B → ℝ)
    (hv : ∀ b, 0 < v b) (hc : ∀ b, ∑ a, p a b = v b)
    (s : A → Bool) (y : B → ℝ) :
    distanceSq p s (project p v s) ≤ distanceSq p s y := by
  apply sum_le_sum
  intro b _
  unfold project
  rw [variance _ _ _ _ (hv b) (hc b), variance _ _ _ _ (hv b) (hc b),
    sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (hv b).le (sq_nonneg _))

variable [DecidableEq A]

/-- The exact formula for the mean squared distance to the target center. -/
theorem expected_distance (p : A → B → ℝ) (v : B → ℝ)
    (hv : ∀ b, 0 < v b) (hc : ∀ b, ∑ a, p a b = v b) :
    avg (fun s => distanceSq p s (project p v s)) =
      ∑ b, v b * (1 - ∑ a, (p a b / v b) ^ 2) := by
  unfold distanceSq project
  rw [avg_sum]
  refine sum_congr rfl fun b _ => ?_
  have aux (s : A → Bool) :=
    variance (v b) (fun a => p a b) s (mean (v b) (fun a => p a b) s) (hv b) (hc b)
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at aux
  simp only [aux, avg_mul, avg_sub, avg_const]
  simp only [mean, signed_sum_sq]

/-- The approximating scalar values may depend on the entire sign table. -/
theorem collision_bound (p : A → B → ℝ) (v : B → ℝ)
    (hv : ∀ b, 0 < v b) (hc : ∀ b, ∑ a, p a b = v b)
    (δ : ℝ) (h : ∀ s, ∃ y, distanceSq p s y ≤ δ) :
    (∑ b, v b * (1 - ∑ a, (p a b / v b) ^ 2)) ≤ δ := by
  rw [← expected_distance p v hv hc]
  apply avg_le
  intro s
  obtain ⟨y, hy⟩ := h s
  exact (project_minimizes p v hv hc s y).trans hy

/-- Apply the argument to both directions of the overlap array. -/
theorem matchingInputs [DecidableEq B] (p : A → B → ℝ) (w : A → ℝ) (v : B → ℝ)
    (hw : ∀ a, 0 < w a) (hv : ∀ b, 0 < v b)
    (hr : ∀ a, ∑ b, p a b = w a) (hc : ∀ b, ∑ a, p a b = v b)
    (ε δ : ℝ) (hrow : ∀ s, ∃ y, distanceSq (fun b a => p a b) s y ≤ ε)
    (hcol : ∀ s, ∃ y, distanceSq p s y ≤ δ) :
    (∑ a, w a * (1 - ∑ b, (p a b / w a) ^ 2)) ≤ ε ∧
    (∑ b, v b * (1 - ∑ a, (p a b / v b) ^ 2)) ≤ δ :=
  ⟨collision_bound (fun b a => p a b) w hw hr ε hrow,
    collision_bound p v hv hc δ hcol⟩


end Sec7.Collision
