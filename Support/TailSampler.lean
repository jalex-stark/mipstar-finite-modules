import Support.RankSampler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Sampling estimates with unnormalized vertex sums and normalized labels. -/
noncomputable section
open Finset Sec4.Characters
namespace RankTail

variable {m : ℕ} {X : Type} {P : Finset X}
abbrev Pair (m : ℕ) := V m × V m
abbrev N (m : ℕ) := Sign.size (V m)

def mean (F : Pair m → ℝ) := (∑ a, F a) / N m ^ 2
def slice (t : V m) (F : Pair m → ℝ) :=
  (∑ a, F a * ((1 + chi t a.1) * (1 + chi t a.2))) / N m ^ 2
def mass (P : Finset X) (F : X → Pair m → ℝ) := ∑ x ∈ P, mean (F x)
def err (P : Finset X) (F : X → Pair m → ℝ) (t : V m) :=
  ∑ x ∈ P, (slice t (F x) - mean (F x))^2

theorem pos (m : ℕ) : 0 < N m := by
  unfold N Sign.size
  exact_mod_cast Fintype.card_pos

private lemma card_sum (c : ℝ) : (∑ _ : Pair m, c) = N m ^ 2 * c := by
  simp [Pair, N, Sign.size, sq]

theorem unit_mean {F : Pair m → ℝ} (h : ∀ a, 0 ≤ F a ∧ F a ≤ 1) :
    0 ≤ mean F ∧ mean F ≤ 1 := by
  unfold mean
  refine ⟨div_nonneg (sum_nonneg (fun a _ => (h a).1)) (sq_nonneg _),
    (div_le_iff₀ (pow_pos (pos m) 2)).mpr ?_⟩
  exact (sum_le_sum (fun a _ => (h a).2)).trans (by rw [card_sum, mul_one, one_mul])

private lemma weight_bound (t : V m) (a : Pair m) :
    0 ≤ (1 + chi t a.1) * (1 + chi t a.2) ∧
      (1 + chi t a.1) * (1 + chi t a.2) ≤ 4 := by
  unfold chi bit
  split <;> split <;> norm_num

theorem unit_err {F : Pair m → ℝ} (h : ∀ a, 0 ≤ F a ∧ F a ≤ 1) (t : V m) :
    (slice t F - mean F)^2 ≤ 16 := by
  have aux : 0 ≤ slice t F ∧ slice t F ≤ 4 := by
    unfold slice
    refine ⟨div_nonneg (sum_nonneg (fun a _ => mul_nonneg (h a).1 (weight_bound t a).1))
      (sq_nonneg _), (div_le_iff₀ (pow_pos (pos m) 2)).mpr ?_⟩
    calc
      _ ≤ ∑ _ : Pair m, (4:ℝ) := by
        apply sum_le_sum
        intro a _
        exact (mul_le_of_le_one_left (weight_bound t a).1 (h a).2).trans (weight_bound t a).2
      _ = _ := by rw [card_sum, mul_comm]
  obtain ⟨h0,h1⟩ := unit_mean h
  nlinarith only [show -4 ≤ slice t F - mean F by linarith,
    show slice t F - mean F ≤ 4 by linarith]

theorem sample {F : Pair m → ℝ} (h : ∀ a, 0 ≤ F a ∧ F a ≤ 1) :
    (∑ t, (slice t F - mean F)^2) ≤ 9 * mean F := by
  have sub (t : V m) :
      slice t F - mean F = (∑ a, F a * RankSampler.kernel t a) / N m ^ 2 := by
    simp only [slice, mean, RankSampler.kernel, mul_sub, mul_one, sum_sub_distrib, sub_div]
  simp only [sub, div_pow, ← sum_div]
  apply (div_le_iff₀ (pow_pos (pow_pos (pos m) 2) 2)).mpr
  refine (RankSampler.sampler F h).trans (le_of_eq ?_)
  change 9 * N m ^ 2 * (∑ a, F a) = 9 * ((∑ a, F a) / N m ^ 2) * (N m ^ 2)^2
  have hp := (pos m).ne'
  field_simp

variable {F : X → Pair m → ℝ} {d : ℝ}

def Except (P : Finset X) (d : ℝ) (R : X → Prop) : Prop :=
  ∃ T : Finset X, (T.card:ℝ) ≤ d ∧ ∀ x ∈ P, x ∉ T → R x

def Travels (P : Finset X) (F : X → Pair m → ℝ) (d : ℝ) (t u : V m) : Prop :=
  ∃ (σ : Equiv.Perm X) (g : Equiv.Perm (V m)),
    (∀ x, σ x ∈ P ↔ x ∈ P) ∧ (∀ v, chi t v = chi u (g v)) ∧
    Except P d (fun x => ∀ a : Pair m, F x a = F (σ x) (g a.1, g a.2))

def Fixed (P : Finset X) (F : X → Pair m → ℝ) (d : ℝ)
    (σ : Equiv.Perm X) (t : V m) : Prop :=
  Except P d fun x => ∀ a : Pair m, chi t a.1 = 1 → chi t a.2 = 1 → F x a = F (σ x) a

theorem perm_sum (σ : Equiv.Perm X) (hσ : ∀ x, σ x ∈ P ↔ x ∈ P) (f : X → ℝ) :
    (∑ x ∈ P, f (σ x)) = ∑ x ∈ P, f x :=
  sum_equiv σ (fun x => (hσ x).symm) (fun _ _ => rfl)

lemma exceptional {R : X → Prop} (h : Except P d R) {c : ℝ} (hc : 0 ≤ c)
    {f g : X → ℝ} (good : ∀ x ∈ P, R x → f x ≤ g x) (bad : ∀ x ∈ P, f x ≤ g x + c) :
    ∑ x ∈ P, f x ≤ (∑ x ∈ P, g x) + c*d := by
  classical
  obtain ⟨T,hT,hg⟩ := h
  calc
    _ ≤ ∑ x ∈ P, (g x + if x ∈ T then c else 0) := by
      apply sum_le_sum
      intro x hx
      by_cases ht : x ∈ T
      · rw [if_pos ht]; exact bad x hx
      · rw [if_neg ht, add_zero]; exact good x hx (hg x hx ht)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ c]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr (card_le_card (show (P.filter fun x => x ∈ T) ⊆ T from
          fun _ h => (mem_filter.mp h).2))).trans hT) hc)

theorem relabel {f g : Pair m → ℝ} {t u : V m} (π : Equiv.Perm (V m))
    (hp : ∀ v, chi t v = chi u (π v))
    (h : ∀ a : Pair m, f a = g (π a.1, π a.2)) :
    mean f = mean g ∧ slice t f = slice u g := by
  constructor
  · unfold mean
    congr 1
    exact Fintype.sum_equiv (Equiv.prodCongr π π) _ _ h
  · unfold slice
    congr 1
    refine Fintype.sum_equiv (Equiv.prodCongr π π) _ _ fun a => ?_
    rw [h a, hp, hp]; rfl

theorem transport (hf : ∀ x ∈ P, ∀ a, 0 ≤ F x a ∧ F x a ≤ 1)
    {t u : V m} (h : Travels P F d t u) : err P F t ≤ err P F u + 16*d := by
  obtain ⟨σ,g,hσ,hg,agree⟩ := h
  unfold err
  conv_rhs => lhs; rw [← perm_sum σ hσ]
  refine exceptional agree (by norm_num : (0:ℝ) ≤ 16) ?_ ?_
  · intro x _ hx
    obtain ⟨a,b⟩ := relabel g hg hx
    rw [a,b]
  · intro x hx
    exact (unit_err (hf x hx) t).trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma disappear {x : V m} {t : V m} (hn : chi t x ≠ 1) : 1 + chi t x = 0 := by
  unfold chi bit at *
  split at hn <;> simp_all

theorem restricted {f g : Pair m → ℝ} {t : V m}
    (h : ∀ a : Pair m, chi t a.1 = 1 → chi t a.2 = 1 → f a = g a) :
    slice t f = slice t g := by
  unfold slice
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases hx : chi t a.1 = 1
  · by_cases hy : chi t a.2 = 1
    · rw [h a hx hy]
    · rw [disappear hy, mul_zero, mul_zero, mul_zero]
  · rw [disappear hx, zero_mul, mul_zero, mul_zero]

end RankTail
