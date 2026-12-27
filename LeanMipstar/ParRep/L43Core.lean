import LeanMipstar.ParRep.Prob

/-!
# `lem:norms-are-close`: the abstract inequality core (BVY, lines 1320–1444)

Fix a coordinate `i`. Over a finite question set `Q` with law `μ` and the "rest" `R = R_{-i}`,
let `H q r ≥ 0` be the unnormalised weight of `(Q_i = q, R_{-i} = r, W_C)` divided by `μ q`
(`Skew.SkewSetup.Hf`), `S q = ∑_r H q r` (so `μ q S q = P(Q_i = q | W_C)`), and
`cR q = μ q H q / (μ q S q)` the conditional law `P_{R_{-i} | q, W_C}` (`condRQ`). The paper's
key structural fact (line 1404) is `H q r = c r · γ_{r,q}²` with `c r ≥ 0` independent of `q`.

From this alone we prove the computation `eq:norms-are-close-0a` together with the triangle
inequalities of the claim `eq:norms-are-close-0`:
`S q₀ · ∑_q μ q ∑_r cR q₀ r |1 - γ_q²/γ_{q₀}²| ≤ A₁/μ q₀ + 3 A₁ + 2 T₄`,
with `A₁ = ∑_q |μ q S q - μ q|` (twice the distance of item 1 of `lem:classical_skew`) and
`T₄ = ∑_q μ q ‖cR q₀ - cR q‖` (item 4).
-/

set_option linter.unusedSectionVars false

namespace MIPStar

namespace BVY4

namespace L43

open Finset

/-- `(1 - t)² ≤ |1 - t²|` for `t ≥ 0` (BVY line 1407: `|a - b|² ≤ |a² - b²|`). -/
theorem l43_sq_le_abs {t : ℝ} (ht : 0 ≤ t) : (1 - t) ^ 2 ≤ |1 - t ^ 2| := by
  have h1 : |1 - t ^ 2| = |1 - t| * (1 + t) := by
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
  rw [h1, ← sq_abs]
  have : |1 - t| ≤ 1 + t := by
    rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (1 - t)]

/-- `(1 - a/b)² ≤ |1 - a²/b²|` for `a, b ≥ 0` (with Lean's `x / 0 = 0`). -/
theorem l43_ratio_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - a / b) ^ 2 ≤ |1 - a ^ 2 / b ^ 2| := by
  rw [← div_pow]; exact l43_sq_le_abs (div_nonneg ha hb)

variable {Q R : Type*} [Fintype Q] [Fintype R]

/-- The conditional law `cR q r = μ q H q r / (μ q ∑_r' H q r')` (the form of `condRQ`). -/
noncomputable def l43cR (μ : Q → ℝ) (H : Q → R → ℝ) (q : Q) (r : R) : ℝ :=
  μ q * H q r / (μ q * ∑ r', H q r')

variable (μ : Q → ℝ) (H : Q → R → ℝ) (g : Q → R → ℝ) (c : R → ℝ) (q₀ : Q)

theorem l43_H_eq (hH0 : ∀ q r, 0 ≤ H q r) {q : Q} (hq : μ q ≠ 0) (r : R) :
    H q r = (∑ r', H q r') * l43cR μ H q r := by
  by_cases hS : ∑ r', H q r' = 0
  · rw [(Finset.sum_eq_zero_iff_of_nonneg fun r _ => hH0 q r).1 hS r (Finset.mem_univ _), hS,
      zero_mul]
  · rw [l43cR, mul_div_mul_left _ _ hq, mul_div_cancel₀ _ hS]

theorem l43_cR_nonneg (hμ0 : ∀ q, 0 ≤ μ q) (hH0 : ∀ q r, 0 ≤ H q r) (q : Q) (r : R) :
    0 ≤ l43cR μ H q r :=
  div_nonneg (mul_nonneg (hμ0 q) (hH0 q r))
    (mul_nonneg (hμ0 q) (Finset.sum_nonneg fun r _ => hH0 q r))

theorem l43_sum_cR_le (hμ0 : ∀ q, 0 ≤ μ q) (hH0 : ∀ q r, 0 ≤ H q r) (q : Q) :
    ∑ r, l43cR μ H q r ≤ 1 := by
  simp only [l43cR, ← Finset.sum_div, ← Finset.mul_sum]
  exact div_le_one_of_le₀ le_rfl (mul_nonneg (hμ0 q) (Finset.sum_nonneg fun r _ => hH0 q r))

theorem l43_tv_le_one (hμ0 : ∀ q, 0 ≤ μ q) (hH0 : ∀ q r, 0 ≤ H q r) (q q' : Q) :
    tvDist (l43cR μ H q) (l43cR μ H q') ≤ 1 := by
  unfold tvDist
  have h : ∑ r, |l43cR μ H q r - l43cR μ H q' r| ≤ ∑ r, l43cR μ H q r + ∑ r, l43cR μ H q' r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have := l43_cR_nonneg μ H hμ0 hH0 q r
    have := l43_cR_nonneg μ H hμ0 hH0 q' r
    rw [abs_le]; constructor <;> linarith
  have := l43_sum_cR_le μ H hμ0 hH0 q
  have := l43_sum_cR_le μ H hμ0 hH0 q'
  linarith

/-- Pointwise form of `eq:norms-are-close-0a`:
`S q₀ · cR q₀ r · |1 - γ_q²/γ_{q₀}²| ≤ |H q₀ r - H q r|`. -/
theorem l43_pointwise (hμ0 : ∀ q, 0 ≤ μ q) (hc : ∀ r, 0 ≤ c r) (hH : ∀ q r, H q r = c r * g q r ^ 2)
    (q : Q) (r : R) :
    (∑ r', H q₀ r') * (l43cR μ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2|) ≤ |H q₀ r - H q r| := by
  have hH0 : ∀ q r, 0 ≤ H q r := fun q r => by rw [hH]; exact mul_nonneg (hc r) (sq_nonneg _)
  have hle : (∑ r', H q₀ r') * l43cR μ H q₀ r ≤ H q₀ r := by
    by_cases hS : μ q₀ * ∑ r', H q₀ r' = 0
    · rw [l43cR, hS, div_zero, mul_zero]; exact hH0 q₀ r
    · have hμ : μ q₀ ≠ 0 := left_ne_zero_of_mul hS
      rw [← l43_H_eq μ H hH0 hμ r]
  by_cases hg : g q₀ r = 0
  · have : H q₀ r = 0 := by rw [hH, hg]; ring
    have h2 : (∑ r', H q₀ r') * l43cR μ H q₀ r = 0 :=
      le_antisymm (this ▸ hle) (mul_nonneg (Finset.sum_nonneg fun r _ => hH0 q₀ r)
        (l43_cR_nonneg μ H hμ0 hH0 q₀ r))
    rw [← mul_assoc, h2, zero_mul]; exact abs_nonneg _
  · rw [← mul_assoc]
    calc (∑ r', H q₀ r') * l43cR μ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2|
        ≤ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = |H q₀ r - H q r| := by
          rw [← abs_of_nonneg (hH0 q₀ r), ← abs_mul, abs_of_nonneg (hH0 q₀ r), hH q₀ r, hH q r]
          congr 1
          field_simp

/-- The triangle step of the claim: `μ q |H q₀ r - H q r| ≤
μ q (|S q₀ - S q| cR q₀ r + S q |cR q₀ r - cR q r|)`. -/
theorem l43_tri (hμ0 : ∀ q, 0 ≤ μ q) (hH0 : ∀ q r, 0 ≤ H q r) (hq₀ : 0 < μ q₀) (q : Q) (r : R) :
    μ q * |H q₀ r - H q r| ≤ μ q * (|∑ r', H q₀ r' - ∑ r', H q r'| * l43cR μ H q₀ r +
      (∑ r', H q r') * |l43cR μ H q₀ r - l43cR μ H q r|) := by
  by_cases hq : μ q = 0
  · rw [hq, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hμ0 q)
  rw [l43_H_eq μ H hH0 hq₀.ne' r, l43_H_eq μ H hH0 hq r]
  have hS : 0 ≤ ∑ r', H q r' := Finset.sum_nonneg fun r _ => hH0 q r
  have ha := l43_cR_nonneg μ H hμ0 hH0 q₀ r
  calc |(∑ r', H q₀ r') * l43cR μ H q₀ r - (∑ r', H q r') * l43cR μ H q r|
      = |(∑ r', H q₀ r' - ∑ r', H q r') * l43cR μ H q₀ r +
          (∑ r', H q r') * (l43cR μ H q₀ r - l43cR μ H q r)| := by ring_nf
    _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hS]

/-- BVY `eq:norms-are-close-0a` combined with the claim `eq:norms-are-close-0` (before
Markov): with `A₁ = ∑_q |μ q S q - μ q|` and `T₄ = ∑_q μ q ‖cR q₀ - cR q‖`,
`S q₀ · ∑_q μ q ∑_r cR q₀ r |1 - γ_q²/γ_{q₀}²| ≤ A₁/μ q₀ + 3A₁ + 2T₄`. -/
theorem l43_core (hμ0 : ∀ q, 0 ≤ μ q) (hμ1 : ∑ q, μ q = 1) (hq₀ : 0 < μ q₀)
    (hc : ∀ r, 0 ≤ c r) (hH : ∀ q r, H q r = c r * g q r ^ 2) :
    (∑ r', H q₀ r') * ∑ q, μ q * ∑ r, l43cR μ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2| ≤
      (∑ q, |μ q * ∑ r', H q r' - μ q|) / μ q₀ + 3 * ∑ q, |μ q * ∑ r', H q r' - μ q| +
        2 * ∑ q, μ q * tvDist (l43cR μ H q₀) (l43cR μ H q) := by
  have hH0 : ∀ q r, 0 ≤ H q r := fun q r => by rw [hH]; exact mul_nonneg (hc r) (sq_nonneg _)
  set S : Q → ℝ := fun q => ∑ r', H q r' with hSdef
  set A₁ := ∑ q, |μ q * S q - μ q| with hA₁
  have hdev : ∀ q, μ q * |S q - 1| = |μ q * S q - μ q| := fun q => by
    rw [← abs_of_nonneg (hμ0 q), ← abs_mul, abs_of_nonneg (hμ0 q)]; ring_nf
  have hS0 : |S q₀ - 1| ≤ A₁ / μ q₀ := by
    rw [le_div_iff₀ hq₀, mul_comm, hdev]
    exact Finset.single_le_sum (f := fun q => |μ q * S q - μ q|) (fun q _ => abs_nonneg _)
      (Finset.mem_univ q₀)
  -- the per-`q` bound
  have hq : ∀ q, S q₀ * (μ q * ∑ r, l43cR μ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2|) ≤
      μ q * |S q₀ - 1| + 3 * |μ q * S q - μ q| +
        2 * (μ q * tvDist (l43cR μ H q₀) (l43cR μ H q)) := by
    intro q
    have hSq : 0 ≤ S q := Finset.sum_nonneg fun r _ => hH0 q r
    have htv0 := tvDist_nonneg (l43cR μ H q₀) (l43cR μ H q)
    have htv1 := l43_tv_le_one μ H hμ0 hH0 q₀ q
    have hsumR := l43_sum_cR_le μ H hμ0 hH0 q₀
    calc S q₀ * (μ q * ∑ r, l43cR μ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2|)
        = μ q * ∑ r, S q₀ * (l43cR μ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2|) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ μ q * ∑ r, |H q₀ r - H q r| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
            l43_pointwise μ H g c q₀ hμ0 hc hH q r) (hμ0 q)
      _ = ∑ r, μ q * |H q₀ r - H q r| := Finset.mul_sum _ _ _
      _ ≤ ∑ r, μ q * (|S q₀ - S q| * l43cR μ H q₀ r +
            S q * |l43cR μ H q₀ r - l43cR μ H q r|) :=
          Finset.sum_le_sum fun r _ => l43_tri μ H q₀ hμ0 hH0 hq₀ q r
      _ = μ q * |S q₀ - S q| * ∑ r, l43cR μ H q₀ r +
            2 * (μ q * S q * tvDist (l43cR μ H q₀) (l43cR μ H q)) := by
          rw [tvDist, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
      _ ≤ μ q * |S q₀ - S q| * 1 +
            2 * (μ q * tvDist (l43cR μ H q₀) (l43cR μ H q) + μ q * |S q - 1|) := by
          gcongr
          · exact mul_nonneg (hμ0 q) (abs_nonneg _)
          · have h1 : S q * tvDist (l43cR μ H q₀) (l43cR μ H q) ≤
                tvDist (l43cR μ H q₀) (l43cR μ H q) + |S q - 1| := by
              have : S q ≤ 1 + |S q - 1| := by
                have := le_abs_self (S q - 1); linarith
              calc S q * tvDist (l43cR μ H q₀) (l43cR μ H q)
                  ≤ (1 + |S q - 1|) * tvDist (l43cR μ H q₀) (l43cR μ H q) :=
                    mul_le_mul_of_nonneg_right this htv0
                _ ≤ _ := by nlinarith [abs_nonneg (S q - 1)]
            calc μ q * S q * tvDist (l43cR μ H q₀) (l43cR μ H q)
                = μ q * (S q * tvDist (l43cR μ H q₀) (l43cR μ H q)) := by ring
              _ ≤ μ q * (tvDist (l43cR μ H q₀) (l43cR μ H q) + |S q - 1|) :=
                  mul_le_mul_of_nonneg_left h1 (hμ0 q)
              _ = _ := by ring
      _ ≤ μ q * |S q₀ - 1| + 3 * |μ q * S q - μ q| +
            2 * (μ q * tvDist (l43cR μ H q₀) (l43cR μ H q)) := by
          rw [← hdev]
          have : |S q₀ - S q| ≤ |S q₀ - 1| + |S q - 1| := by
            rw [abs_sub_comm (S q) 1]; exact abs_sub_le _ _ _
          have := mul_le_mul_of_nonneg_left this (hμ0 q)
          nlinarith [hμ0 q]
  calc S q₀ * ∑ q, μ q * ∑ r, l43cR μ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2|
      = ∑ q, S q₀ * (μ q * ∑ r, l43cR μ H q₀ r * |1 - g q r ^ 2 / g q₀ r ^ 2|) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ q, (μ q * |S q₀ - 1| + 3 * |μ q * S q - μ q| +
          2 * (μ q * tvDist (l43cR μ H q₀) (l43cR μ H q))) := Finset.sum_le_sum fun q _ => hq q
    _ = |S q₀ - 1| + 3 * A₁ + 2 * ∑ q, μ q * tvDist (l43cR μ H q₀) (l43cR μ H q) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ A₁ / μ q₀ + 3 * A₁ + 2 * ∑ q, μ q * tvDist (l43cR μ H q₀) (l43cR μ H q) := by
        linarith

end L43

end BVY4

end MIPStar
