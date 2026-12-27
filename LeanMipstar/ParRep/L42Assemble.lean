import LeanMipstar.ParRep.L42Main
import LeanMipstar.ParRep.L42Statements
import LeanMipstar.ParRep.L42Purify

/-!
# `XiChangeTrace` from `claim:xi-change-y` (BVY `lem:unitary_bounds`, lines 1290–1314)

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), proof of `lem:unitary_bounds`.

`xiChangeTrace_of`: `XiChangeY` (`claim:xi-change-y`) implies `L42.XiChangeTrace`. The three
bounds come from the purification claims (`xi_purification`, `xi_purification_bot`,
`lambda_purification_bot`), which turn the distances `tdXY`, `tdY`, `tdX` of `L42Main` into
the distances of `eq:E_A_1`, `eq:E_A_2`, and:

* `tdXY`: `eq:E_A_1` directly (`α⁻⁴ ≤ α⁻⁵`);
* `tdY`: `eq:E_A_1` restricted to `x = ⊥` (line 1296, "conditioning on `X = ⊥`, which occurs
  with probability `α`": `μ(x₀, y) = α μ_Y(y)`), losing a factor `1/α`;
* `tdX`: `eq:E_A_2` restricted to `y = ⊥` (`μ(x, y₀) = α μ_X(x)`), losing `1/α`.

`XiChangeX` is not needed: in the paper it is used only inside the proof of `claim:xi-change-y`.
-/

open Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false

namespace MIPStar.BVY4.L42

open SkewReal BVYStates GammaReal QInfo

/-- One row of a nonnegative double sum is at most the double sum. -/
theorem row_le_dsum_L42 {X Y : Type*} [Fintype X] [Fintype Y] {f : X → Y → ℝ}
    (hf : ∀ x y, 0 ≤ f x y) (y₀ : Y) : ∑ x, f x y₀ ≤ ∑ x, ∑ y, f x y :=
  Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (f := fun y => f x y) (fun y _ => hf x y) (Finset.mem_univ y₀)

/-- One column of a nonnegative double sum is at most the double sum. -/
theorem col_le_dsum_L42 {X Y : Type*} [Fintype X] [Fintype Y] {f : X → Y → ℝ}
    (hf : ∀ x y, 0 ≤ f x y) (x₀ : X) : ∑ y, f x₀ y ≤ ∑ x, ∑ y, f x y :=
  Finset.single_le_sum (f := fun x => ∑ y, f x y)
    (fun x _ => Finset.sum_nonneg fun y _ => hf x y) (Finset.mem_univ x₀)

theorem avgI_smul_L42 {n : ℕ} (C : Finset (Fin n)) (c : ℝ) (f : COut C → ℝ) :
    avgI C (fun i => c * f i) = c * avgI C f := by
  unfold avgI; rw [← Finset.mul_sum]; ring

/-- BVY, proof of `lem:unitary_bounds` (lines 1290–1314): `claim:xi-change-y` together with
`clm:xi-purification` and `clm:lambda-purification` gives `XiChangeTrace` (with `K₀ = K`). -/
theorem xiChangeTrace_of (hy : XiChangeY) : XiChangeTrace := by
  obtain ⟨K, hK, hY⟩ := hy
  refine ⟨K, hK, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ ι _ _ G α x₀ y₀ n C hG hα0 hα1 St hC hW hsym
  obtain ⟨h1, h2⟩ := hY X Y A B ι G α x₀ y₀ n C hG hα0 hα1 St hC hW hsym
  have hδ := deltaC_nonneg C hG hα0 hα1 St.corr_isProb hW
  set b := K * deltaC C G α x₀ y₀ St.corr ^ (1 / 2 : ℝ)
  have hb : 0 ≤ b := mul_nonneg hK.le (Real.rpow_nonneg hδ _)
  have hα4 : b / α ^ 4 ≤ b / α ^ 5 :=
    div_le_div_of_nonneg_left hb (by positivity)
      (pow_le_pow_of_le_one hα0.le hα1.le (by norm_num))
  have hα5 : α⁻¹ * (b / α ^ 4) = b / α ^ 5 := by
    field_simp
  have hL := lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) (St := St) hW
  set E1 := fun i => ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
    traceNorm (xiEA G α x₀ y₀ C St r (.inl x) y - xiEA G α x₀ y₀ C St r (.inl x) y₀) ^ 2
  set E2 := fun i => ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
    traceNorm (lamEB G α x₀ y₀ C St r (.inr y) x - lamEB G α x₀ y₀ C St r (.inr y) x₀) ^ 2
  refine ⟨?_, ?_, ?_⟩
  · -- `tdX`: `eq:E_A_2` at `y = ⊥`.
    refine le_trans (avgI_mono C (g := fun i => α⁻¹ * E2 i) fun i => ?_) ?_
    · change _ ≤ α⁻¹ * E2 i
      simp only [E2]
      rw [avgTdX, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← mul_assoc, mul_comm α⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hL i r)
      rw [le_inv_mul_iff₀ hα0, Finset.mul_sum]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        (row_le_dsum_L42 (fun x y => mul_nonneg (G.μ_nonneg x y) (sq_nonneg _)) y₀)
      rw [tdX, traceNorm_sub_comm (traceA (pureState (phiT G α x₀ y₀ C St r x₀ y₀))),
        lambda_purification_bot x₀ y₀ St hα0 hα1, lambda_purification_bot x₀ y₀ St hα0 hα1,
        hG.μ_right x, Game.μX]
      ring
    · rw [avgI_smul_L42, ← hα5]
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hα0.le)
  · -- `tdY`: `eq:E_A_1` at `x = ⊥`.
    refine le_trans (avgI_mono C (g := fun i => α⁻¹ * E1 i) fun i => ?_) ?_
    · change _ ≤ α⁻¹ * E1 i
      simp only [E1]
      rw [avgTdY, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← mul_assoc, mul_comm α⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hL i r)
      rw [le_inv_mul_iff₀ hα0, Finset.mul_sum]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
        (col_le_dsum_L42 (fun x y => mul_nonneg (G.μ_nonneg x y) (sq_nonneg _)) x₀)
      rw [tdY, traceNorm_sub_comm (traceB (pureState (phiT G α x₀ y₀ C St r x₀ y₀))),
        xi_purification_bot x₀ y₀ St hα0 hα1, xi_purification_bot x₀ y₀ St hα0 hα1,
        hG.μ_left y, Game.μY]
      ring
    · rw [avgI_smul_L42, ← hα5]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hα0.le)
  · -- `tdXY`: `eq:E_A_1` directly.
    refine le_trans (avgI_mono C fun i => le_of_eq ?_) (h1.trans hα4)
    simp only [E1, avgTdXY, tdXY, xi_purification x₀ y₀ St hα0 hα1]

end MIPStar.BVY4.L42
