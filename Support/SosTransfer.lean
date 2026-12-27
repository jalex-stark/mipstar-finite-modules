import Support.SosWords
import Support.SosBlocks

/-! Quantitative sum-of-squares transfer from a family of block axes to
the exact original generator list. Both directions use word identities
inside the same presented group, also for a proper subgroup. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate
variable {I S : Type} [Fintype I] [Nonempty I]

structure Witness (R : Set (FreeGroup S)) (u : I → FreeGroup S) where
  A : Type
  K : Type
  [finiteA : Fintype A]
  [inh : Nonempty A]
  [field : Field K]
  [finiteK : Fintype K]
  x : A → K → PresentedGroup R
  addition : ∀ i, Axis (x i)
  pairs : ∀ i j, i ≠ j → Compatible (x i) (x j)
  size : (Fintype.card A - 1)^2 < Fintype.card K
  L : ℕ
  M : ℕ
  letters : ∀ i, Reaches (Function.uncurry x) L (PresentedGroup.mk R (u i))
  axes : ∀ j, Reaches (fun i => PresentedGroup.mk R (u i)) M (Function.uncurry x j)
attribute [instance] Witness.finiteA Witness.inh Witness.field Witness.finiteK

namespace Witness
variable {R : Set (FreeGroup S)} {u : I → FreeGroup S} (w : Witness R u)

def steps := ⌈2 * penalty (w.A × w.K) w.L * penalty I w.M / gap w.A w.K⌉₊

omit [Nonempty I] in
theorem sufficient :
    2 * penalty (w.A × w.K) w.L * penalty I w.M ≤ 1 + (w.steps:ℝ) * gap w.A w.K :=
  le_trans ((div_le_iff₀ (gap_pos w.size)).mp (Nat.le_ceil _))
    (le_add_of_nonneg_left zero_le_one)

def time := 16 * (((w.steps:ℝ)*w.steps)*penalty I w.M + 1)

omit [Nonempty I] in
theorem time_ge : 1 ≤ w.time := by
  have h := penalty_nn I w.M
  unfold time
  linarith only [mul_nonneg (mul_self_nonneg (w.steps:ℝ)) h]

omit [Nonempty I] in
theorem formula : changeRate w.steps (penalty I w.M) / 4 = w.time⁻¹ := by
  unfold time changeRate
  rw [show (16:ℝ) = 4*4 by norm_num,mul_assoc (4:ℝ),mul_inv,div_eq_mul_inv,mul_comm,mul_inv,mul_inv]

theorem certificate (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹) :
    ∃ (J : Type) (_ : Fintype J) (z : J → GA (PresentedGroup R)),
      SOS R (lazyD u) w.time⁻¹ z := by
  have h := (blocks w.x w.addition w.pairs w.size).change (walk_pos _) (walk_self _)
    (by_words w.letters) (by_words w.axes) (penalty_nn _ _) (penalty_nn _ _) w.steps w.sufficient
  rw [w.formula,← push_walk R u σ hs] at h
  exact h

theorem endpoint (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    {t : ℝ} (ht : w.time ≤ t) :
    ∃ (μ : ℝ) (J : Type) (_ : Fintype J) (z : J → GA (PresentedGroup R)),
      SOS R (lazyD u) μ z ∧ 0 < μ ∧ μ ≤ 1 ∧ 1 ≤ t*μ := by
  obtain ⟨J,f,z,h⟩ := w.certificate σ hs
  have p : 0 < w.time := zero_lt_one.trans_le w.time_ge
  exact ⟨_,J,f,z,h,inv_pos.mpr p,inv_le_one_of_one_le₀ w.time_ge,
    by rw [← div_eq_mul_inv]; exact (one_le_div p).mpr ht⟩

end Witness
end RootSOS
