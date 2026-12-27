import FiniteModules.Rates
import Mathlib.Data.Fintype.Order

/-! Recover a *single* exponent from rapid stability. The parameter
in the contradiction is allowed to grow arbitrarily fast. -/
noncomputable section
namespace FiniteModules.Power
open Filter Topology Sec7.Smooth

theorem threshold {X : Type} (cost error : X → ℝ) (nn : ∀ x, 0 ≤ cost x)
    (stable : ∀ k : ℕ → ℕ, ∀ x : ℕ → X,
      Rapid atTop k (cost ∘ x) → Rapid atTop k (error ∘ x)) :
    ∃ r : ℕ, ∀ K : ℕ, r + 2 ≤ K → ∀ x, cost x ≤ 1 / (K : ℝ) ^ (r+1) →
      error x ≤ 1 / (K : ℝ) := by
  by_contra! bad
  choose k hk x low high using bad
  have pos (i) : (1:ℝ) ≤ k i := by exact_mod_cast (show 1 ≤ k i by have := hk i; omega)
  have top : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ k i by have := hk i; omega) tendsto_id
  have ht : Tendsto (fun i => (k i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp top
  have small : Rapid atTop k (cost ∘ x) := by
    intro j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht.inv_tendsto_atTop
      (Eventually.of_forall fun i => mul_nonneg (by positivity) (nn _)) ?_
    filter_upwards [eventually_ge_atTop j] with i hi
    have hp := zero_lt_one.trans_le (pos i)
    calc
      _ ≤ (k i : ℝ) ^ i * (1 / (k i : ℝ) ^ (i+1)) :=
        mul_le_mul (pow_le_pow_right₀ (pos i) hi) (low i) (nn _) (by positivity)
      _ = (k i : ℝ)⁻¹ := by rw [pow_succ]; field_simp
  obtain ⟨i,hi⟩ := ((stable k x small 1).eventually (gt_mem_nhds zero_lt_one)).exists
  change (k i : ℝ) ^ 1 * error (x i) < 1 at hi
  rw [pow_one,mul_comm] at hi
  exact hi.not_ge ((div_lt_iff₀ (zero_lt_one.trans_le (pos i))).mp (high i)).le

theorem uniform {S : Type} [Fintype S] {X : S → Type}
    (cost error : ∀ s, X s → ℝ) (nn : ∀ s x, 0 ≤ cost s x)
    (stable : ∀ s, ∀ k : ℕ → ℕ, ∀ x : ℕ → X s,
      Rapid atTop k (cost s ∘ x) → Rapid atTop k (error s ∘ x)) :
    ∃ r : ℕ, ∀ K : ℕ, r + 2 ≤ K → ∀ s x, cost s x ≤ 1 / (K : ℝ) ^ (r+1) →
      error s x ≤ 1 / (K : ℝ) := by
  choose n hn using fun s => threshold (cost s) (error s) (nn s) (stable s)
  let r := Finset.univ.sup n
  refine ⟨r,fun K hK s x hx => ?_⟩
  have h : n s ≤ r := Finset.le_sup (f := n) (Finset.mem_univ s)
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hp := zero_lt_one.trans_le hk
  exact hn s K (by omega) x (hx.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hk (Nat.succ_le_succ h))))

/-- The weighted estimate coming from the bad fraction bound. -/
theorem average {k : ℕ → ℕ} {c e : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hc : Rapid atTop k c) (nn : ∀ i, 0 ≤ e i) (r : ℕ)
    (budget : ∀ i K : ℕ, r + 2 ≤ K →
      1 / (K : ℝ) ^ (r+1) * (e i - 1 / (K : ℝ)) ≤ c i) :
    Rapid atTop k e := by
  have ht : Tendsto (fun i => (k i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  intro j
  have hu := ht.inv_tendsto_atTop.add (hc (j+(j+1)*(r+1)))
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun i => mul_nonneg (by positivity) (nn i)) ?_
  filter_upwards [hk.eventually (eventually_ge_atTop (r+2))] with i hi
  change r + 2 ≤ k i at hi
  have hp : 0 < (k i : ℝ) := by exact_mod_cast (show 0 < k i by omega)
  have hK := hi.trans (Nat.le_self_pow (Nat.succ_ne_zero j) (k i))
  have h := budget i (k i ^ (j+1)) hK
  rw [Nat.cast_pow, one_div, inv_mul_le_iff₀ (by positivity), sub_le_iff_le_add'] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le j)).trans_eq ?_
  rw [mul_add, pow_add (k i : ℝ) j ((j+1)*(r+1)), pow_mul, mul_assoc]
  congr 1
  rw [Pi.inv_apply, pow_succ]
  field_simp

end FiniteModules.Power
