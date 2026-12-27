import Support.SosWideMean

/-! Transfer with an inverse gap controlled by the number of axes
and word lengths even when the field is exponentially large. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate

lemma wide_separated (A K : Type) [Fintype A] [Nonempty A] [Field K] [Fintype K]
    (size : (Fintype.card A - 1)^2 < Fintype.card K)
    (large : 4*(Fintype.card A)^2 ≤ Fintype.card K) :
    (gap A K)⁻¹ ≤ 4 * (Fintype.card A : ℝ) := by
  let n : ℝ := Fintype.card A
  let q : ℝ := Fintype.card K
  have hn : 0 < n := by unfold n; positivity
  have hq : 0 < q := by unfold q; positivity
  have hl : 4*n^2 ≤ q := by unfold n q; exact_mod_cast large
  have hg : 2*n ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by linarith only [hl])
  rw [inv_le_iff_one_le_mul₀ (gap_pos size)]
  change 1 ≤ 4*n * ((2*n)⁻¹ * (1-(n-1)*(Real.sqrt q)⁻¹))
  rw [← mul_assoc,show 4*n*(2*n)⁻¹=2 by field_simp; norm_num,← div_eq_mul_inv]
  have u : (n-1)/Real.sqrt q ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

variable {I S : Type} [Fintype I] [Nonempty I]
namespace Witness
variable {R : Set (FreeGroup S)} {u : I → FreeGroup S} (w : Witness R u)

def wideSteps := ⌈2 * (4 * penalty w.A w.L) * penalty I w.M / gap w.A w.K⌉₊

omit [Nonempty I] in
theorem wide_sufficient :
    2 * (4 * penalty w.A w.L) * penalty I w.M ≤ 1 + (w.wideSteps:ℝ) * gap w.A w.K :=
  le_trans ((div_le_iff₀ (gap_pos w.size)).mp (Nat.le_ceil _))
    (le_add_of_nonneg_left zero_le_one)

def wideTime := 16 * (((w.wideSteps:ℝ)*w.wideSteps)*penalty I w.M + 1)

omit [Nonempty I] in
theorem wideTime_ge : 1 ≤ w.wideTime := by
  have h := penalty_nn I w.M
  unfold wideTime
  linarith only [mul_nonneg (mul_self_nonneg (w.wideSteps:ℝ)) h]

omit [Nonempty I] in
theorem wide_formula : changeRate w.wideSteps (penalty I w.M) / 4 = w.wideTime⁻¹ := by
  unfold wideTime changeRate
  rw [show (16:ℝ) = 4*4 by norm_num,mul_assoc (4:ℝ),mul_inv,div_eq_mul_inv,mul_comm,mul_inv,mul_inv]

theorem wide_certificate (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹) :
    ∃ (J : Type) (_ : Fintype J) (z : J → GA (PresentedGroup R)),
      SOS R (lazyD u) w.wideTime⁻¹ z := by
  have h := (blocks w.x w.addition w.pairs w.size).change (walk_pos _) (walk_self _)
    (wide_words w.x w.addition w.letters) (by_words w.axes) (mul_nonneg (by norm_num) (penalty_nn _ _)) (penalty_nn _ _)
    w.wideSteps w.wide_sufficient
  rw [w.wide_formula,← push_walk R u σ hs] at h
  exact h

theorem wide_endpoint (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    {t : ℝ} (ht : w.wideTime ≤ t) :
    ∃ (μ : ℝ) (J : Type) (_ : Fintype J) (z : J → GA (PresentedGroup R)),
      SOS R (lazyD u) μ z ∧ 0 < μ ∧ μ ≤ 1 ∧ 1 ≤ t*μ := by
  obtain ⟨J,f,z,h⟩ := w.wide_certificate σ hs
  have p : 0 < w.wideTime := zero_lt_one.trans_le w.wideTime_ge
  exact ⟨_,J,f,z,h,inv_pos.mpr p,inv_le_one_of_one_le₀ w.wideTime_ge,
    by rw [← div_eq_mul_inv]; exact (one_le_div p).mpr ht⟩

end Witness
end RootSOS
