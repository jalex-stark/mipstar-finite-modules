import LeanMipstar.ParRep.L42YTgt
import LeanMipstar.ParRep.L42Main

/-!
# BVY `claim:xi-change-y` (lines 1166–1262)

`xiChangeY_of : XiChangeX → XiChangeY`. Averaging the per-coordinate bound `targetY_le` over
`i ∉ C`:

* `𝔼_I gY ≤ 2 ln 2 · K' δ` by Pinsker (line 1180) and `claim:xi-change-x`, and `gY ≤ 4`, so
  `𝔼_I gY ≤ (2 ln 2 · K' + 4) √δ` (`avg_gY_le`);
* `𝔼_I tvI ≤ 2√δ + 12√δ/α²` by `lem:classical_skew` (`avg_tvI_le`);
* so `𝔼_I tY ≤ 16 (2 ln 2 · K' + 116) √δ / α⁴` (`alg_final`).
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42.XiY

open SkewReal BVYStates GammaReal QInfo

/-- The final arithmetic: with `t = 1/α ≥ 1`, `16 t (a + 8 b) ≤ 16 (c + 112) s t⁴`. -/
theorem alg_final {α s c a b T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (ha : a ≤ c * s) (hb : b ≤ 2 * s + 12 * s / α ^ 2) (hT : T ≤ 16 / α * (a + 8 * b)) :
    T ≤ 16 * (c + 112) * s / α ^ 4 := by
  set t := α⁻¹ with ht
  have ht1 : 1 ≤ t := (one_le_inv₀ hα0).2 hα1.le
  have e1 : 16 / α = 16 * t := by rw [ht]; ring
  have e2 : 12 * s / α ^ 2 = 12 * s * t ^ 2 := by rw [ht]; ring
  have e3 : 16 * (c + 112) * s / α ^ 4 = 16 * (c + 112) * s * t ^ 4 := by rw [ht]; ring
  rw [e1] at hT
  rw [e2] at hb
  rw [e3]
  have t0 : 0 ≤ t := by linarith
  have h1 := mul_le_mul_of_nonneg_left ha t0
  have h2 := mul_le_mul_of_nonneg_left hb t0
  have t3 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
  have h3 : t ≤ t ^ 4 := by nlinarith
  have h4 : t ^ 3 ≤ t ^ 4 := by nlinarith
  have k1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hs)
  have k2 := mul_le_mul_of_nonneg_left h3 hs
  have k3 := mul_le_mul_of_nonneg_left h4 hs
  have : t * (12 * s * t ^ 2) = 12 * (s * t ^ 3) := by ring
  nlinarith

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  {St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB}
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
  (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ St.corr)
include hm hW

/-- `𝔼_I tvI ≤ 2√δ + 12√δ/α²` (`lem:classical_skew`, items 1–3). -/
theorem avg_tvI_le :
    avgI C (tvI hG hα0 hα1 (St := St)) ≤
      2 * √(deltaC C G α x₀ y₀ St.corr) + 12 * √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 := by
  have h1 := real_skew_1 (C := C) (hG := hG) (hα0 := hα0) (hα1 := hα1)
    (hcorr := St.corr_isProb) hm hW
  have h2 := real_skew_2 (C := C) (hG := hG) (hα0 := hα0) (hα1 := hα1)
    (hcorr := St.corr_isProb) hm hW
  have h3 := real_skew_3 (C := C) (hG := hG) (hα0 := hα0) (hα1 := hα1)
    (hcorr := St.corr_isProb) hm hW
  rw [← avgI_def] at h1 h2 h3
  unfold tvI
  rw [avgI_add, avgI_add, avgI_const_mul]
  exact (add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left h3 zero_le_two)) h1).trans_eq
    (by ring)

variable (K' : ℝ) (hK' : 0 < K')
include hK'

/-- `𝔼_I gY ≤ (2 ln 2 · K' + 4) √δ`, from `eq:xi-change-1` with constant `K'`. -/
theorem avg_gY_le
    (hX : (((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) * ∑ i, ∑ o, ∑ r,
        ((lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : ℝ) : EReal) *
          mutualInfo (xiYE G α x₀ y₀ C St r o) ≤
      ((K' * deltaC C G α x₀ y₀ St.corr : ℝ) : EReal))) :
    avgI C (gY hG hα0 hα1 (St := St)) ≤
      (2 * Real.log 2 * K' + 4) * √(deltaC C G α x₀ y₀ St.corr) := by
  have hl : 0 < 2 * Real.log 2 := by have := Real.log_pos one_lt_two; linarith
  have hδ := deltaC_nonneg C hG hα0 hα1 St.corr_isProb hW
  have hs : ((∑ i, ∑ o, ∑ r, lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
      (∑ y, wYi G α x₀ y₀ C St r o y * dY G α x₀ y₀ C St r o y) / (2 * Real.log 2) : ℝ) :
        EReal) ≤ ∑ i, ∑ o, ∑ r, ((lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : ℝ) : EReal) *
          mutualInfo (xiYE G α x₀ y₀ C St r o) := by
    rw [coe_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [coe_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [coe_sum]
    exact Finset.sum_le_sum fun r _ => pinsker_orY hG hα0 hα1 hW i o r
  have hN : (0 : EReal) ≤ ((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) :=
    EReal.coe_nonneg.2 (by positivity)
  have h := (mul_le_mul_of_nonneg_left hs hN).trans hX
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
  have he : ∑ i, ∑ o, ∑ r, lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
      (∑ y, wYi G α x₀ y₀ C St r o y * dY G α x₀ y₀ C St r o y) / (2 * Real.log 2) =
        (∑ i, gY hG hα0 hα1 (C := C) (St := St) i) / (2 * Real.log 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gY, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_div]
  rw [he] at h
  have hA : avgI C (gY hG hα0 hα1 (St := St)) ≤
      2 * Real.log 2 * (K' * deltaC C G α x₀ y₀ St.corr) := by
    rw [avgI_def]
    have : (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, gY hG hα0 hα1 (C := C) (St := St) i =
        2 * Real.log 2 * ((1 / ((n - C.card : ℕ) : ℝ)) *
          ((∑ i, gY hG hα0 hα1 (C := C) (St := St) i) / (2 * Real.log 2))) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h hl.le
  have h4 : avgI C (gY hG hα0 hα1 (St := St)) ≤ 4 := by
    calc _ ≤ avgI C (fun _ => (4 : ℝ)) := avgI_mono C fun i => gY_le_four hG hα0 hα1 hW i
      _ = 4 := avgI_const C hm 4
  set δ := deltaC C G α x₀ y₀ St.corr
  have hsq := Real.sqrt_nonneg δ
  have hc : 0 ≤ 2 * Real.log 2 * K' := by positivity
  by_cases h1 : δ ≤ 1
  · have hsq1 : √δ ≤ 1 := Real.sqrt_le_one.mpr h1
    have hd : δ ≤ √δ := by
      have := Real.mul_self_sqrt hδ
      nlinarith
    have := mul_le_mul_of_nonneg_left hd hc
    nlinarith
  · have hsq1 : 1 ≤ √δ := Real.one_le_sqrt.mpr (by linarith)
    nlinarith

/-- `𝔼_I gX ≤ (2 ln 2 · K' + 4) √δ`, from `eq:xi-change-2` with constant `K'`. -/
theorem avg_gX_le
    (hX : (((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) * ∑ i, ∑ o, ∑ r,
        ((lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : ℝ) : EReal) *
          mutualInfo (lamXE G α x₀ y₀ C St r o) ≤
      ((K' * deltaC C G α x₀ y₀ St.corr : ℝ) : EReal))) :
    avgI C (gX hG hα0 hα1 (St := St)) ≤
      (2 * Real.log 2 * K' + 4) * √(deltaC C G α x₀ y₀ St.corr) := by
  have hl : 0 < 2 * Real.log 2 := by have := Real.log_pos one_lt_two; linarith
  have hδ := deltaC_nonneg C hG hα0 hα1 St.corr_isProb hW
  have hs : ((∑ i, ∑ o, ∑ r, lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
      (∑ x, wXi G α x₀ y₀ C St r o x * dX G α x₀ y₀ C St r o x) / (2 * Real.log 2) : ℝ) :
        EReal) ≤ ∑ i, ∑ o, ∑ r, ((lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : ℝ) : EReal) *
          mutualInfo (lamXE G α x₀ y₀ C St r o) := by
    rw [coe_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [coe_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [coe_sum]
    exact Finset.sum_le_sum fun r _ => pinsker_orX hG hα0 hα1 hW i o r
  have hN : (0 : EReal) ≤ ((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) :=
    EReal.coe_nonneg.2 (by positivity)
  have h := (mul_le_mul_of_nonneg_left hs hN).trans hX
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
  have he : ∑ i, ∑ o, ∑ r, lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
      (∑ x, wXi G α x₀ y₀ C St r o x * dX G α x₀ y₀ C St r o x) / (2 * Real.log 2) =
        (∑ i, gX hG hα0 hα1 (C := C) (St := St) i) / (2 * Real.log 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gX, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_div]
  rw [he] at h
  have hA : avgI C (gX hG hα0 hα1 (St := St)) ≤
      2 * Real.log 2 * (K' * deltaC C G α x₀ y₀ St.corr) := by
    rw [avgI_def]
    have : (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, gX hG hα0 hα1 (C := C) (St := St) i =
        2 * Real.log 2 * ((1 / ((n - C.card : ℕ) : ℝ)) *
          ((∑ i, gX hG hα0 hα1 (C := C) (St := St) i) / (2 * Real.log 2))) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h hl.le
  have h4 : avgI C (gX hG hα0 hα1 (St := St)) ≤ 4 := by
    calc _ ≤ avgI C (fun _ => (4 : ℝ)) := avgI_mono C fun i => gX_le_four hG hα0 hα1 hW i
      _ = 4 := avgI_const C hm 4
  set δ := deltaC C G α x₀ y₀ St.corr
  have hsq := Real.sqrt_nonneg δ
  have hc : 0 ≤ 2 * Real.log 2 * K' := by positivity
  by_cases h1 : δ ≤ 1
  · have hsq1 : √δ ≤ 1 := Real.sqrt_le_one.mpr h1
    have hd : δ ≤ √δ := by
      have := Real.mul_self_sqrt hδ
      nlinarith
    have := mul_le_mul_of_nonneg_left hd hc
    nlinarith
  · have hsq1 : 1 ≤ √δ := Real.one_le_sqrt.mpr (by linarith)
    nlinarith

end MIPStar.BVY4.L42.XiY

namespace MIPStar.BVY4.L42

open SkewReal BVYStates GammaReal QInfo XiY

/-- BVY `claim:xi-change-y` (line 1166): `eq:E_A_1` and `eq:E_A_2` follow from
`claim:xi-change-x`, with constant `16 (2 ln 2 · K' + 116)` where `K'` is the constant of
`claim:xi-change-x`. -/
theorem xiChangeY_of (hx : XiChangeX) : XiChangeY := by
  obtain ⟨K', hK', hX⟩ := hx
  have hc : 0 ≤ 2 * Real.log 2 * K' + 4 := by
    have := Real.log_pos one_lt_two; positivity
  refine ⟨16 * (2 * Real.log 2 * K' + 4 + 112), by positivity, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ ι _ _ G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym
  obtain ⟨hXa, hXb⟩ := hX X Y A B ι G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym
  have hδ := deltaC_nonneg C hG hα0 hα1 St.corr_isProb hW
  rw [← Real.sqrt_eq_rpow]
  have ht := avg_tvI_le hG hα0 hα1 hm hW
  constructor
  · refine alg_final hα0 hα1 (Real.sqrt_nonneg _) hc
      (avg_gY_le hG hα0 hα1 hm hW K' hK' hXa) ht
      ((avgI_mono C fun i => targetY_le hG hα0 hα1 hW i).trans_eq
        (by rw [avgI_const_mul, avgI_add, avgI_const_mul]))
  · refine alg_final hα0 hα1 (Real.sqrt_nonneg _) hc
      (avg_gX_le hG hα0 hα1 hm hW K' hK' hXb) ht
      ((avgI_mono C fun i => targetX_le hG hα0 hα1 hW i).trans_eq
        (by rw [avgI_const_mul, avgI_add, avgI_const_mul]))

end MIPStar.BVY4.L42
