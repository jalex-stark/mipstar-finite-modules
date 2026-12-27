import LeanMipstar.ParRep.L52Strategy

/-!
# BVY lines 1752–1773: winning probabilities under the two laws of the main lemma

* `sum_lawFull_win`: under `P_{X_i Y_i R_{-i} A_i B_i | W_C}` (`lawFull`), the probability that
  coordinate `i` is won is `P(W_{C ∪ {i}})/P(W_C)`.
* `sum_lawModel_win_le`: under the model law `P_{R|W_C} μ Q_{AB|r,x,y}` (`lawModel`), the
  probability of winning is at most the average over `r` of the winning probabilities of any
  strategies `S_r` whose correlations dominate `Q_{AB|r,x,y}`.
* `sum_win_le_add_tvDist`: an event's probability changes by at most twice the total variation
  distance (`tvDist` carries the factor `1/2`).
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

namespace L52

open SkewReal BVYStates GammaReal Skew.SkewSetup

/-- For `0 ≤ w ≤ 1`, `∑ Q w ≤ ∑ P w + 2 ‖P - Q‖` (with `‖·‖ = tvDist`, which has the `1/2`). -/
theorem sum_win_le_add_tvDist {Ω : Type*} [Fintype Ω] (P Q w : Ω → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∀ x, w x ≤ 1) : ∑ x, Q x * w x ≤ ∑ x, P x * w x + 2 * tvDist P Q := by
  unfold tvDist
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← sub_le_iff_le_add',
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← sub_mul, abs_sub_comm]
  calc (Q x - P x) * w x ≤ |Q x - P x| * w x :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 x)
    _ ≤ |Q x - P x| := mul_le_of_le_one_right (abs_nonneg _) (hw1 x)

/-- A weighted average with weights `≥ 0` summing to `1` is attained or beaten somewhere. -/
theorem exists_le_of_sum_weights {R : Type*} [Fintype R] (wt g : R → ℝ) (hw : ∀ r, 0 ≤ wt r)
    (hs : ∑ r, wt r = 1) (v : ℝ) (hv : v ≤ ∑ r, wt r * g r) : ∃ r, v ≤ g r := by
  have hne : (Finset.univ : Finset R).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ g hne
  refine ⟨r, hv.trans ?_⟩
  calc ∑ r', wt r' * g r' ≤ ∑ r', wt r' * g r :=
        Finset.sum_le_sum fun r' _ => mul_le_mul_of_nonneg_left (hr r' (Finset.mem_univ _)) (hw r')
    _ = g r := by rw [← Finset.sum_mul, hs, one_mul]

/-- If `𝔼_I f ≥ c` then `f i ≥ c` for some `i ∉ C`. -/
theorem exists_le_of_avgI {n : ℕ} {C : Finset (Fin n)} (hm : C.card < n) (f : COut C → ℝ)
    (c : ℝ) (h : c ≤ avgI C f) : ∃ i, c ≤ f i := by
  by_contra hn
  push_neg at hn
  have hne : Nonempty (COut C) := nonempty_COut C hm
  obtain ⟨i⟩ := hne
  have hlt : avgI C f < c := by
    rw [avgI_def] at *
    have hpos : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by
      have : 0 < n - C.card := Nat.sub_pos_of_lt hm
      exact_mod_cast this
    have hsum : ∑ j, f j < ∑ _j : COut C, c :=
      Finset.sum_lt_sum (fun j _ => (hn j).le) ⟨i, Finset.mem_univ _, hn i⟩
    rw [Finset.sum_const, Finset.card_univ, card_COut, nsmul_eq_mul] at hsum
    calc 1 / ((n - C.card : ℕ) : ℝ) * ∑ j, f j
        < 1 / ((n - C.card : ℕ) : ℝ) * (((n - C.card : ℕ) : ℝ) * c) :=
          mul_lt_mul_of_pos_left hsum (by positivity)
      _ = c := by field_simp
  linarith

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- `𝟙[W_{C ∪ {j}}] = 𝟙[W_C] 𝟙[V(x_j, y_j, a_j, b_j)]`. -/
theorem winC_insert (G : Game X Y A B) {n : ℕ} (C : Finset (Fin n)) (j : Fin n)
    (x : Fin n → X) (y : Fin n → Y) (a : Fin n → A) (b : Fin n → B) :
    winC (insert j C) G x y a b =
      winC C G x y a b * (if G.V (x j) (y j) (a j) (b j) = true then 1 else 0) := by
  unfold winC
  simp only [Finset.forall_mem_insert]
  by_cases h1 : G.V (x j) (y j) (a j) (b j) = true <;>
    by_cases h2 : ∀ i ∈ C, G.V (x i) (y i) (a i) (b i) = true <;> simp [h1, h2]

/-- `P(W_{[n]})` is the winning probability of the strategy in `Gⁿ`. -/
theorem probWC_univ_eq_winProb {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y}
    (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ}
    (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    probWC Finset.univ G α x₀ y₀ corr = (G.pow n).winProb corr := by
  rw [probWC_eq _ hG hα0 hα1]
  unfold Game.winProb
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold winC
  simp only [Finset.mem_univ, true_imp_iff, Game.pow, decide_eq_true_eq]
  split_ifs <;> ring

/-- Commuting a sum past five nested sums. -/
theorem sum_comm_five {P O X1 X2 X3 X4 M : Type*} [Fintype P] [Fintype O] [Fintype X1]
    [Fintype X2] [Fintype X3] [Fintype X4] [AddCommMonoid M]
    (F : P → O → X1 → X2 → X3 → X4 → M) :
    ∑ p, ∑ o, ∑ a, ∑ b, ∑ c, ∑ d, F p o a b c d =
      ∑ o, ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, F p o a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- The indicator that the `i`-th coordinate is won, on the sample space of the main lemma. -/
noncomputable def winI (G : Game X Y A B) {n : ℕ} {C : Finset (Fin n)} {i : COut C}
    (p : (X × Y) × RR C X Y A B i × (A × B)) : ℝ :=
  if G.V p.1.1 p.1.2 p.2.2.1 p.2.2.2 = true then 1 else 0

theorem winI_nonneg (G : Game X Y A B) {n : ℕ} {C : Finset (Fin n)} {i : COut C}
    (p : (X × Y) × RR C X Y A B i × (A × B)) : 0 ≤ winI G p := by
  unfold winI; split_ifs <;> norm_num

theorem winI_le_one (G : Game X Y A B) {n : ℕ} {C : Finset (Fin n)} {i : COut C}
    (p : (X × Y) × RR C X Y A B i × (A × B)) : winI G p ≤ 1 := by
  unfold winI; split_ifs <;> norm_num

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- BVY line 1760: `P(W_i | W_C) = P(W_{C ∪ {i}})/P(W_C)` is the probability, under
`P_{X_i Y_i R_{-i} A_i B_i | W_C}`, that coordinate `i` is won. -/
theorem sum_lawFull_win (i : COut C) :
    ∑ p, lawFull G α x₀ y₀ C St i p * winI G p =
      probWC (insert i.1 C) G α x₀ y₀ St.corr / probWC C G α x₀ y₀ St.corr := by
  unfold lawFull
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul]
  rw [sum_comm_five]
  unfold probWC
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun xs _ =>
    Finset.sum_congr rfl fun ys _ => Finset.sum_congr rfl fun as _ =>
    Finset.sum_congr rfl fun bs _ => ?_
  set p₀ : (X × Y) × RR C X Y A B i × (A × B) :=
    ((xs i.1, ys i.1), ((fun c => (xs c.1, ys c.1)), (fun j => ω j.1.1), (rIn C as, rIn C bs)),
      (as i.1, bs i.1)) with hp₀
  rw [Finset.sum_eq_single_of_mem p₀ (Finset.mem_univ _)]
  · rw [if_pos ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩, winC_insert, mul_assoc]
    rfl
  · rintro ⟨⟨x, y⟩, ⟨t0, om, v⟩, a, b⟩ _ hne
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    apply hne
    simp only at h1 h2 h3 h4 h5 h6 h7
    subst h1 h2 h3 h4 h5 h7
    rw [hp₀]
    rw [show om = fun j => ω j.1.1 from funext h6]

/-- Regrouping a sum over `(X × Y) × R × (A × B)` as `∑_r ∑_x ∑_y ∑_a ∑_b`. -/
theorem sum_triple_eq {R : Type*} [Fintype R] (F : R → X → Y → A → B → ℝ) :
    ∑ p : (X × Y) × R × (A × B), F p.2.1 p.1.1 p.1.2 p.2.2.1 p.2.2.2 =
      ∑ r, ∑ x, ∑ y, ∑ a, ∑ b, F r x y a b := by
  simp only [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

variable (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

include hα0 hα1 in
/-- BVY lines 1762–1770: the probability of winning under the model law is at most the
`P_{R|W_C}`-average of the winning probabilities of strategies `S_r` dominating `Q_{AB|r,x,y}`. -/
theorem sum_lawModel_win_le (hW : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C)
    (U : (i : COut C) → RR C X Y A B i → X → Matrix ιA ιA ℂ)
    (V : (i : COut C) → RR C X Y A B i → Y → Matrix ιB ιB ℂ)
    (S : RR C X Y A B i → QStrategy X Y A B ιA ιB)
    (hS : ∀ r x y a b, qLaw G α x₀ y₀ C St r (U i r x) (V i r y) x y a b ≤ (S r).corr x y a b) :
    ∑ p, lawModel G α x₀ y₀ C hG hα0 hα1 St i U V p * winI G p ≤
      ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * G.winProb (S r).corr := by
  have h := sum_triple_eq (R := RR C X Y A B i) fun r x y a b =>
    lawR G α x₀ y₀ C hG hα0 hα1 St i r * G.μ x y *
      qLaw G α x₀ y₀ C St r (U i r x) (V i r y) x y a b *
      (if G.V x y a b = true then 1 else 0)
  simp only at h
  unfold lawModel winI
  rw [h]
  unfold Game.winProb
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hl := lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i r
  have hμ := G.μ_nonneg x y
  have hq := hS r x y a b
  split_ifs
  · rw [mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hμ) hl
  · simp

end L52

end BVY4

end MIPStar
