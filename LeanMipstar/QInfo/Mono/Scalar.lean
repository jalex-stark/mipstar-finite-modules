import Mathlib

/-!
# Scalar facts for monotonicity of relative entropy

* `MIPStar.QInfo.Mono.integral_logRatio`: the integral representation
  `p log p - p log q = ∫₀^∞ (p² / (q + s p) - p / (1 + s)) ds` for `p, q > 0`.
* `MIPStar.QInfo.Mono.quad_le` / `quad_eq`: `2 Re(x̄ k) - a |x|² ≤ |k|² / a`, with equality at
  `x = k / a` (the scalar case of `⟨K, A⁻¹ K⟩ = sup_X (2 Re⟨X, K⟩ - ⟨X, A X⟩)`).
-/

open MeasureTheory Set Filter Topology

namespace MIPStar.QInfo.Mono

/-- Antiderivative of the integrand of `integral_logRatio`. -/
noncomputable def logRatioPrim (p q s : ℝ) : ℝ := p * Real.log (q + s * p) - p * Real.log (1 + s)

lemma hasDerivAt_logRatioPrim {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 ≤ s) :
    HasDerivAt (logRatioPrim p q) (p ^ 2 / (q + s * p) - p / (1 + s)) s := by
  have h1 : 0 < q + s * p := by positivity
  have h2 : 0 < 1 + s := by positivity
  have d1 : HasDerivAt (fun s => q + s * p) p s := by
    simpa using ((hasDerivAt_id s).mul_const p).const_add q
  have d2 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by
    simpa using (hasDerivAt_id s).const_add 1
  have := ((d1.log h1.ne').const_mul p).sub ((d2.log h2.ne').const_mul p)
  convert this using 1
  field_simp

lemma tendsto_logRatioPrim {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (logRatioPrim p q) atTop (𝓝 (p * Real.log p)) := by
  have hlim : Tendsto (fun s : ℝ => p + (q - p) * (1 + s)⁻¹) atTop (𝓝 p) := by
    have : Tendsto (fun s : ℝ => (1 + s)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ 1 tendsto_id).inv_tendsto_atTop
    simpa using (this.const_mul (q - p)).const_add p
  have hlog := ((Real.continuousAt_log hp.ne').tendsto.comp hlim).const_mul p
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have h1 : 0 < q + s * p := by positivity
  have h2 : 0 < 1 + s := by positivity
  simp only [Function.comp, logRatioPrim]
  rw [← mul_sub, ← Real.log_div h1.ne' h2.ne']
  congr 2
  field_simp
  ring

/-- **Integral representation of `p log p - p log q`.** -/
theorem integral_logRatio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun s => p ^ 2 / (q + s * p) - p / (1 + s)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (p ^ 2 / (q + s * p) - p / (1 + s)) =
        p * Real.log p - p * Real.log q := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (logRatioPrim p q)
      (p ^ 2 / (q + s * p) - p / (1 + s)) s := fun s hs => hasDerivAt_logRatioPrim hp hq hs
  have h0 : logRatioPrim p q 0 = p * Real.log q := by simp [logRatioPrim]
  have hlim := tendsto_logRatioPrim hp hq
  have key : ∀ s, 0 ≤ s → p ^ 2 / (q + s * p) - p / (1 + s) =
      p * (p - q) / ((q + s * p) * (1 + s)) := by
    intro s hs
    have h1 : 0 < q + s * p := by positivity
    have h2 : 0 < 1 + s := by positivity
    field_simp
    ring
  rcases le_total q p with hqp | hpq
  · have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ p ^ 2 / (q + s * p) - p / (1 + s) := by
      intro s hs
      have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
      rw [key s hs0]
      have h1 : 0 < q + s * p := by positivity
      have h2 : 0 < 1 + s := by linarith
      exact div_nonneg (mul_nonneg hp.le (sub_nonneg.2 hqp)) (mul_pos h1 h2).le
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim, h0]
  · have hneg : ∀ s ∈ Ioi (0 : ℝ), p ^ 2 / (q + s * p) - p / (1 + s) ≤ 0 := by
      intro s hs
      rw [key s (le_of_lt hs)]
      have h1 : 0 < q + (s : ℝ) * p := by have := hs.out; positivity
      have h2 : 0 < 1 + (s : ℝ) := by have := hs.out; linarith
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.2 hpq)
    refine ⟨integrableOn_Ioi_deriv_of_nonpos' hd hneg hlim, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonpos' hd hneg hlim, h0]

/-- The weighted scalar integral, allowing degenerate cases: if `q = 0` then `P p = 0`. -/
theorem integral_logRatio_weighted {P p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : q = 0 → P * p = 0) :
    IntegrableOn (fun s => P * (p ^ 2 / (q + s * p) - p / (1 + s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), P * (p ^ 2 / (q + s * p) - p / (1 + s)) =
        P * (p * Real.log p - p * Real.log q) := by
  by_cases hPp : P * p = 0
  · rcases mul_eq_zero.1 hPp with h0 | h0 <;> simp [h0]
  rcases hp.eq_or_lt with hp0 | hp0
  · exact absurd (by rw [← hp0, mul_zero]) hPp
  rcases hq.eq_or_lt with hq0 | hq0
  · exact absurd (h hq0.symm) hPp
  obtain ⟨hi, he⟩ := integral_logRatio hp0 hq0
  exact ⟨hi.const_mul P, by rw [integral_const_mul, he]⟩

/-- `2 Re(x̄ k) - a |x|² ≤ |k|² / a` for `a ≥ 0` (with `k = 0` when `a = 0`). -/
theorem quad_le {a : ℝ} (ha : 0 ≤ a) {k : ℂ} (hk : a = 0 → k = 0) (x : ℂ) :
    2 * (star x * k).re - a * Complex.normSq x ≤ Complex.normSq k / a := by
  rcases ha.eq_or_lt with h0 | h0
  · subst h0; simp [hk rfl]
  rw [le_div_iff₀ h0]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  nlinarith [sq_nonneg (k.re - a * x.re), sq_nonneg (k.im - a * x.im)]

/-- Equality in `quad_le` at `x = k / a`. -/
theorem quad_eq {a : ℝ} {k : ℂ} (hk : a = 0 → k = 0) :
    2 * (star (k / (a : ℂ)) * k).re - a * Complex.normSq (k / (a : ℂ)) =
      Complex.normSq k / a := by
  by_cases h0 : a = 0
  · simp [h0, hk h0]
  rw [Complex.normSq_div, Complex.normSq_ofReal, star_div₀, Complex.star_def,
    Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
    Complex.div_ofReal_re,
    Complex.ofReal_re]
  field_simp
  ring

end MIPStar.QInfo.Mono
