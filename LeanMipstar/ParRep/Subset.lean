import LeanMipstar.ParRep.Section4Statements

/-!
# BVY `prop:subset` (anchoring paper, Section 5.2, line 1709)

Proves `MIPStar.BVY4.subsetProp : BVY4.SubsetProp`.

**Argument.** The paper samples a multiset of `t` i.i.d. indices and bounds the expected
conditional losing probability. We use instead a deterministic greedy chain (the brief allows
this; it gives the paper's conclusion with a better size bound): with `q = 1 - ε/2`, start at
`C₀ = ∅`; while `𝔼_I P(W_i | W_C) < q`, some `i ∉ C` has `P(W_{C ∪ {i}}) < q · P(W_C)`, and we add
it. After `k` steps `P(W_{C_k}) ≤ q^k`, while `P(W_{C_k}) ≥ P(W) > 0` (monotonicity), so the
chain stops within `k = ⌊t⌋₊` steps, where `t = (8/ε) log₂ (4/(ε P(W)))`: indeed
`q^k ≤ exp(-εk/2)` and `εk/2 > εt/2 - ε/2 ≥ 4 ln (4/(ε P(W))) - 1/2 > ln (1/P(W))`.
Since `t ≥ 16 > 0` and `n ≥ 2t`, we get `k ≤ t < n`, so `|C| < n` (and `n = 0` is excluded by
the hypothesis). The only facts about `P` used are `0 ≤ P(W_C) ≤ 1` and that `P(W_C)` is
antitone in `C`.
-/

open Real

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

open SkewReal

namespace Subset

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ}
  {corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)}

theorem winC_anti {C D : Finset (Fin n)} (h : C ⊆ D) (x : Fin n → X) (y : Fin n → Y)
    (a : Fin n → A) (b : Fin n → B) : winC D G x y a b ≤ winC C G x y a b := by
  unfold winC
  by_cases hD : ∀ i ∈ D, G.V (x i) (y i) (a i) (b i) = true
  · rw [if_pos hD, if_pos fun i hi => hD i (h hi)]
  · rw [if_neg hD]; split_ifs <;> norm_num

theorem winC_le_one (C : Finset (Fin n)) (x : Fin n → X) (y : Fin n → Y)
    (a : Fin n → A) (b : Fin n → B) : winC C G x y a b ≤ 1 := by
  unfold winC; split_ifs <;> norm_num

theorem winC_nonneg (C : Finset (Fin n)) (x : Fin n → X) (y : Fin n → Y)
    (a : Fin n → A) (b : Fin n → B) : 0 ≤ winC C G x y a b := by
  unfold winC; split_ifs <;> norm_num

variable (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (hcorr : corr.IsProb)

include hG hα0 hα1 hcorr in
/-- `P(W_C)` is antitone in `C`. -/
theorem probWC_anti {C D : Finset (Fin n)} (h : C ⊆ D) :
    probWC D G α x₀ y₀ corr ≤ probWC C G α x₀ y₀ corr := by
  rw [probWC_eq C hG hα0 hα1, probWC_eq D hG hα0 hα1]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  exact mul_le_mul_of_nonneg_left (winC_anti h x y a b)
    (mul_nonneg ((G.pow n).μ_nonneg x y) (hcorr.nonneg x y a b))

include hG hα0 hα1 hcorr in
theorem probWC_le_one (C : Finset (Fin n)) : probWC C G α x₀ y₀ corr ≤ 1 := by
  rw [probWC_eq C hG hα0 hα1]
  calc _ ≤ ∑ x, ∑ y, ∑ a, ∑ b, (G.pow n).μ x y * corr x y a b := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        exact mul_le_of_le_one_right
          (mul_nonneg ((G.pow n).μ_nonneg x y) (hcorr.nonneg x y a b)) (winC_le_one C x y a b)
    _ = ∑ x, ∑ y, (G.pow n).μ x y := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [← Finset.mul_sum, hcorr.sum_eq_one x y, mul_one]
    _ ≤ 1 := (G.pow n).sum_μ_le_one

/-- If every term is at least `c`, so is the average `𝔼_I`. -/
theorem le_avgI_of_forall {C : Finset (Fin n)} (hC : C.card < n) (f : COut C → ℝ) (c : ℝ)
    (hf : ∀ i, c ≤ f i) : c ≤ avgI C f := by
  unfold avgI
  have hm : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hC
  have hs : ((n - C.card : ℕ) : ℝ) * c ≤ ∑ i, f i := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (COut C)) f c fun i _ => hf i
    rwa [Finset.card_univ, card_COut, nsmul_eq_mul] at this
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]
  linarith

include hG hα0 hα1 hcorr in
/-- The greedy chain: for every `k < n` there is `C` with `|C| ≤ k` that is either good or has
`P(W_C) ≤ (1 - ε/2)^k`. -/
theorem chain (ε : ℝ) (_hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : 0 < probWC Finset.univ G α x₀ y₀ corr) :
    ∀ k : ℕ, k < n → ∃ C : Finset (Fin n), C.card ≤ k ∧
      ((C.card < n ∧ 1 - ε / 2 ≤ avgI C fun i =>
          probWC (insert i.1 C) G α x₀ y₀ corr / probWC C G α x₀ y₀ corr) ∨
        probWC C G α x₀ y₀ corr ≤ (1 - ε / 2) ^ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, by simp, Or.inr (by simpa using probWC_le_one hG hα0 hα1 hcorr ∅)⟩
  | succ k ih =>
    intro hk
    obtain ⟨C, hCk, hC⟩ := ih (by omega)
    rcases hC with hgood | hbad
    · exact ⟨C, by omega, Or.inl hgood⟩
    · have hCn : C.card < n := by omega
      by_cases hg : 1 - ε / 2 ≤ avgI C fun i =>
          probWC (insert i.1 C) G α x₀ y₀ corr / probWC C G α x₀ y₀ corr
      · exact ⟨C, by omega, Or.inl ⟨hCn, hg⟩⟩
      · have hpos : 0 < probWC C G α x₀ y₀ corr :=
          lt_of_lt_of_le hW (probWC_anti hG hα0 hα1 hcorr (Finset.subset_univ C))
        have : ∃ i : COut C, probWC (insert i.1 C) G α x₀ y₀ corr /
            probWC C G α x₀ y₀ corr < 1 - ε / 2 := by
          by_contra hne
          push_neg at hne
          exact hg (le_avgI_of_forall hCn _ _ hne)
        obtain ⟨i, hi⟩ := this
        rw [div_lt_iff₀ hpos] at hi
        refine ⟨insert i.1 C, ?_, Or.inr ?_⟩
        · rw [Finset.card_insert_of_notMem i.2]; omega
        · rw [pow_succ]
          have hq : 0 ≤ 1 - ε / 2 := by linarith
          nlinarith

/-- The numeric core: with `P = P(W) ∈ (0,1]`, `k = ⌊t⌋₊` satisfies `(1 - ε/2)^k < P`. -/
theorem pow_lt (ε P : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hP : 0 < P) (hP1 : P ≤ 1) :
    (1 - ε / 2) ^ ⌊8 / ε * logb 2 (4 / (ε * P))⌋₊ < P := by
  set t := 8 / ε * logb 2 (4 / (ε * P))
  set k := ⌊t⌋₊
  have hεP : 0 < ε * P := mul_pos hε hP
  have hx1 : 4 ≤ 4 / (ε * P) := by
    rw [le_div_iff₀ hεP]; nlinarith
  have hlog4 : (1 : ℝ) < log 4 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  have hlx : log 4 ≤ log (4 / (ε * P)) := Real.log_le_log (by norm_num) hx1
  have hlogb : log (4 / (ε * P)) ≤ logb 2 (4 / (ε * P)) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have hl2 : log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have : 0 ≤ log (4 / (ε * P)) := by linarith
    nlinarith
  have hlogsplit : log (4 / (ε * P)) = log 4 - log ε - log P := by
    rw [Real.log_div (by norm_num) hεP.ne', Real.log_mul hε.ne' hP.ne']; ring
  have hlε : log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hlP : log P ≤ 0 := Real.log_nonpos hP.le hP1
  have hk : t - 1 < k := Nat.sub_one_lt_floor t
  have ht : ε * t / 2 = 4 * logb 2 (4 / (ε * P)) := by
    simp only [t]; field_simp; ring
  -- `ε k / 2 > -log P`
  have hkey : -log P < ε * k / 2 := by
    have : ε * (t - 1) / 2 < ε * k / 2 := by
      have := mul_lt_mul_of_pos_left hk hε; linarith
    have h2 : ε * (t - 1) / 2 = ε * t / 2 - ε / 2 := by ring
    rw [h2, ht] at this
    linarith
  have hq0 : 0 ≤ 1 - ε / 2 := by linarith
  have hqe : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
    have := Real.add_one_le_exp (-(ε / 2)); linarith
  calc (1 - ε / 2) ^ k ≤ Real.exp (-(ε / 2)) ^ k := pow_le_pow_left₀ hq0 hqe k
    _ = Real.exp (k * -(ε / 2)) := (Real.exp_nat_mul _ k).symm
    _ < P := by
        rw [← Real.lt_log_iff_exp_lt hP]; linarith

end Subset

open Subset in
/-- **BVY `prop:subset`** (line 1709), proved by a greedy chain instead of the paper's random
multiset; see the module docstring. -/
theorem subsetProp : SubsetProp := by
  intro X Y A B _ _ _ _ _ _ _ _ ιA ιB _ _ _ _ G α x₀ y₀ n hG hα0 hα1 St ε hε hε1 hW hn
  have hcorr := St.corr_isProb
  set P := probWC Finset.univ G α x₀ y₀ St.corr
  have hP1 : P ≤ 1 := probWC_le_one hG hα0 hα1 hcorr _
  set t := 8 / ε * logb 2 (4 / (ε * P))
  -- `t ≥ 16`, hence `t < n`
  have hεP : 0 < ε * P := mul_pos hε hW
  have hL : 2 ≤ logb 2 (4 / (ε * P)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), le_div_iff₀ hεP]
    norm_num; nlinarith
  have ht0 : 0 < t := by positivity
  have htn : t < n := by
    have : 16 / ε * logb 2 (4 / (ε * P)) = 2 * t := by simp only [t]; ring
    linarith
  set k := ⌊t⌋₊
  have hkt : (k : ℝ) ≤ t := Nat.floor_le ht0.le
  have hkn : k < n := by exact_mod_cast lt_of_le_of_lt hkt htn
  obtain ⟨C, hCk, hC⟩ := chain hG hα0 hα1 hcorr ε hε hε1 hW k hkn
  rcases hC with ⟨hCn, hgood⟩ | hbad
  · refine ⟨C, le_trans (by exact_mod_cast hCk) hkt, hCn, hgood⟩
  · exfalso
    have h1 : P ≤ probWC C G α x₀ y₀ St.corr :=
      probWC_anti hG hα0 hα1 hcorr (Finset.subset_univ C)
    have h2 := pow_lt ε P hε hε1 hW hP1
    linarith

end BVY4

end MIPStar
