import Support.Sec7.BinTransport
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Slow choices of bin width, radius and crossing threshold

All limits are along an arbitrary filter. The divergent integer scale is a cap
on the radius and supplies a strictly positive floor for widths at zero error.
-/

noncomputable section
open Filter Topology Finset
namespace Sec7.Scales

variable {ι S : Type*} {f : Filter ι} {k : ι → ℕ} {e : ι → ℝ}

/-- Strictly positive even at coordinates where the error vanishes. -/
def width (n : ℕ) (a : ℝ) : ℝ := Real.sqrt |a| + 1 / ((n : ℝ) + 1)

theorem width_pos (n : ℕ) (a : ℝ) : 0 < width n a := by
  unfold width
  positivity

theorem width_zero (hk : Tendsto k f atTop) (he : Tendsto e f (𝓝 0)) :
    Tendsto (fun i => width (k i) (e i)) f (𝓝 0) := by
  have hs : Tendsto (fun i => Real.sqrt |e i|) f (𝓝 0) := by simpa using he.abs.sqrt
  have ht : Tendsto (fun i => 1 / ((k i : ℝ) + 1)) f (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  simpa only [width, zero_add] using hs.add ht

theorem div_width_zero (k : ι → ℕ) (he : Tendsto e f (𝓝 0)) :
    Tendsto (fun i => e i / width (k i) (e i)) f (𝓝 0) := by
  have hs : Tendsto (fun i => Real.sqrt |e i|) f (𝓝 0) := by simpa using he.abs.sqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => norm_nonneg _) ?_
  intro i
  change ‖e i / width (k i) (e i)‖ ≤ Real.sqrt |e i|
  have hw := width_pos (k i) (e i)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have h : Real.sqrt |e i| ≤ width (k i) (e i) := by
    unfold width
    exact le_add_of_nonneg_right (by positivity)
  simpa only [Real.mul_self_sqrt (abs_nonneg _)] using
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg |e i|)

/-- One common bin mesh for both directions and every generator. -/
theorem bin_width [Fintype S] (ε δ : ι → S → ℝ) (hk : Tendsto k f atTop)
    (hε : ∀ s, Tendsto (fun i => ε i s) f (𝓝 0))
    (hδ : ∀ s, Tendsto (fun i => δ i s) f (𝓝 0)) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ Tendsto d f (𝓝 0) ∧
      Tendsto (fun i => Real.exp (d i)) f (𝓝 1) ∧
      Tendsto (fun i => BinTransport.budget (ε i) (δ i) (d i)) f (𝓝 0) := by
  let w (i : ι) := ∑ s, (ε i s + δ i s)
  have hw : Tendsto w f (𝓝 0) := by
    simpa only [zero_add, sum_const_zero, w] using
      tendsto_finset_sum (univ : Finset S) (fun s _ => (hε s).add (hδ s))
  have ht := width_zero hk hw
  refine ⟨_, fun i => width_pos (k i) (w i), ht, by simpa using ht.rexp, ?_⟩
  simpa only [BinTransport.budget, w, zero_add] using hw.add (div_width_zero k hw)

/-- Specialization to uniform generator errors. -/
theorem uniform_budget (S : Type*) [Fintype S] {a b : ι → ℝ}
    (hk : Tendsto k f atTop) (ha : Tendsto a f (𝓝 0)) (hb : Tendsto b f (𝓝 0)) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ Tendsto d f (𝓝 0) ∧
      Tendsto (fun i => Real.exp (d i)) f (𝓝 1) ∧
      Tendsto (fun i => BinTransport.budget (fun _ : S => a i) (fun _ => b i) (d i))
        f (𝓝 0) :=
  bin_width (fun i (_ : S) => a i) (fun i _ => b i) hk (fun _ => ha) (fun _ => hb)

/-- Maximize the integer radius subject to the cap and a square-root error bound.
The default radius of zero on exceptional coordinates is harmless. -/
def radius (q n : ℕ) (a : ℝ) : ℕ :=
  Nat.findGreatest (fun m => ((q : ℝ) + 1)^m * Real.sqrt |a| ≤ 1) n

theorem radius_le (q n : ℕ) (a : ℝ) : radius q n a ≤ n := Nat.findGreatest_le n

private theorem fixed_radius (q m : ℕ) (he : Tendsto e f (𝓝 0)) :
    ∀ᶠ i in f, ((q : ℝ) + 1)^m * Real.sqrt |e i| ≤ 1 := by
  have hs : Tendsto (fun i => Real.sqrt |e i|) f (𝓝 0) := by simpa using he.abs.sqrt
  have ht := hs.const_mul (((q : ℝ) + 1)^m)
  rw [mul_zero] at ht
  exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h

theorem radius_top (q : ℕ) (hk : Tendsto k f atTop) (he : Tendsto e f (𝓝 0)) :
    Tendsto (fun i => radius q (k i) (e i)) f atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [hk.eventually (eventually_ge_atTop m), fixed_radius q m he] with i hi hj
  exact Nat.le_findGreatest (P := fun t => ((q : ℝ) + 1)^t * Real.sqrt |e i| ≤ 1) hi hj

theorem enlarged_zero (q : ℕ) (k : ι → ℕ) (he : Tendsto e f (𝓝 0)) :
    Tendsto (fun i => ((q : ℝ) + 1)^radius q (k i) (e i) * e i) f (𝓝 0) := by
  have hs : Tendsto (fun i => Real.sqrt |e i|) f (𝓝 0) := by simpa using he.abs.sqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [fixed_radius q 0 he] with i hi
  have hcut : ((q : ℝ) + 1)^radius q (k i) (e i) * Real.sqrt |e i| ≤ 1 :=
    Nat.findGreatest_spec (P := fun t => ((q : ℝ) + 1)^t * Real.sqrt |e i| ≤ 1)
      (Nat.zero_le (k i)) hi
  have hm := mul_le_mul_of_nonneg_right hcut (Real.sqrt_nonneg |e i|)
  rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _), one_mul] at hm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (show 0 ≤ ((q : ℝ) + 1)^radius q (k i) (e i) by positivity)]
  exact hm

/-- Slow radii preserve vanishing relator error after enlargement, while still
making the geometric heat error vanish. -/
theorem slow_radius (q : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hk : Tendsto k f atTop) (he : Tendsto e f (𝓝 0)) :
    ∃ K : ι → ℕ, (∀ i, K i ≤ k i) ∧ Tendsto K f atTop ∧
      Tendsto (fun i => ((q : ℝ) + 1)^K i * e i) f (𝓝 0) ∧
      Tendsto (fun i => r^K i) f (𝓝 0) := by
  have hK := radius_top q hk he
  exact ⟨_, fun i => radius_le q (k i) (e i), hK, enlarged_zero q k he,
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').comp hK⟩

/-- The two terms of the weighted crossing bound in the finite partition
estimate admit a common vanishing threshold for Markov's inequality. -/
theorem crossing_threshold (q : ℕ) (C : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hk : Tendsto k f atTop) (he : Tendsto e f (𝓝 0)) :
    ∃ (K : ι → ℕ) (ξ : ι → ℝ), (∀ i, K i ≤ k i) ∧ Tendsto K f atTop ∧
      (∀ i, 0 < ξ i) ∧ Tendsto ξ f (𝓝 0) ∧
      Tendsto (fun i => (2 * q * C * (((q : ℝ) + 1)^K i * e i) +
        (4 / 3) * (16 * q * r^K i)) / ξ i) f (𝓝 0) := by
  obtain ⟨K, hle, hK, hsum, hpow⟩ := slow_radius q hr hr' hk he
  have h : Tendsto (fun i => 2 * q * C * (((q : ℝ) + 1)^K i * e i) +
      (4 / 3) * (16 * q * r^K i)) f (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hsum.const_mul (2 * q * C)).add
      ((hpow.const_mul (16 * (q : ℝ))).const_mul (4 / 3))
  exact ⟨K, _, hle, hK, fun i => width_pos (k i) _, width_zero hk h, div_width_zero k h⟩

end Sec7.Scales
