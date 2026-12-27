import Support.Sec4.Characters
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-!
# Choosing the rank for binary correction

For a fixed number d of algebra generators, the numerical constants B and D
from the paper satisfy the rank condition in the finite correction step in
every sufficiently large rank. This only checks their numerical growth.
-/

noncomputable section
open Filter Topology Polynomial
namespace Sec4.Rank

def B (d m : ℕ) : ℝ := 10^4 * (1 + (d : ℝ) + m)^2

def D (d m : ℕ) : ℝ :=
  B d (m-1) + 2 * ((m-1 : ℕ) : ℝ) * (1 + 2 * B d (m-1))

theorem B_one (d m : ℕ) : 1 ≤ B d m := by
  have h : (1 : ℝ) ≤ (1 + (d : ℝ) + m)^2 := by
    have h₀ : (1 : ℝ) ≤ 1 + (d : ℝ) + m :=
      le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
    nlinarith only [h₀]
  unfold B
  linarith only [h]

theorem D_one (d m : ℕ) : 1 ≤ D d m := by
  have hB : 0 < B d (m-1) := zero_lt_one.trans_le (B_one _ _)
  exact le_add_of_le_of_nonneg (B_one _ _) (by positivity)

/-- A fixed polynomial divided by the number of binary labels tends to zero. -/
theorem polynomial_limit (p : ℝ[X]) :
    Tendsto (fun m : ℕ => p.eval (m : ℝ) / 2^m) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, add_div, zero_add] using hp.add hq
  | monomial k a =>
    simpa only [eval_monomial, ← mul_div_assoc, mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).const_mul a

private def bPoly (d : ℕ) (x : ℝ[X]) : ℝ[X] :=
  C (10^4) * (1 + C (d : ℝ) + x)^2

private def dPoly (d : ℕ) : ℝ[X] :=
  bPoly d (X - 1) + C 2 * (X - 1) * (1 + C 2 * bPoly d (X - 1))

private def numerator (d : ℕ) : ℝ[X] :=
  C 6144 * (dPoly d)^2 * C 72 * (bPoly d X)^2

theorem ratio_limit (d : ℕ) :
    Tendsto (fun m => 6144 * (D d m)^2 * 72 * (B d m)^2 /
      Sign.size (Characters.V m)) atTop (𝓝 0) := by
  refine (polynomial_limit (numerator d)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp [numerator, dPoly, bPoly, B, D, Nat.cast_sub hm, Characters.size]

/-- All the rank requirements, including the lower bound for the root
construction and the degree requirement for the Fourier estimate. -/
theorem eventually_ready (d : ℕ) :
    ∀ᶠ m in atTop, 5 ≤ m ∧ 2 ≤ Fintype.card (Characters.V m) ∧
      1 ≤ D d m ∧ 6144 * (D d m)^2 * 72 * (B d m)^2 /
        Sign.size (Characters.V m) ≤ 1 / 4 := by
  filter_upwards [eventually_ge_atTop 5,
    (ratio_limit d).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with m hm h
  exact ⟨hm, Characters.two_le (le_trans (by decide) hm), D_one d m, le_of_lt h⟩

end Sec4.Rank
