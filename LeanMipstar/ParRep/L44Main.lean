import LeanMipstar.ParRep.L44Op
import LeanMipstar.ParRep.L44Avg

/-!
# BVY Section 4.4: `prop:local_unitaries` from `lem:unitary_bounds` and `lem:norms-are-close`

Bavarian–Vidick–Yuen, anchored parallel repetition (`scratch/refs/bvy/anchoring-arxiv.tex`,
lines 1445–1565). Main results:

* `L44.good_i_bound` (`claim:good-i-2` averaged over `R_{-i} | W_C` and `XY ∼ μ`): for an index
  `i` that is good for both lemmas, the error of the unitaries `U ⊗ V` is at most
  `(2 + 2η^{-1/2}) B + 4 ‖P_{R|⊥⊥} - P_R‖ + (4 + 2α⁻¹) √N₁ + 2η^{-1/2} (1 + α⁻¹) √N₂`, where
  `B`, `N₁`, `N₂` are the bounds of `lem:unitary_bounds` and `lem:norms-are-close`.
* `L44.localUnitaries_of : UnitaryBounds → NormsAreClose → LocalUnitaries`, with the explicit
  constant `K = 8 K₁ + 2 K₂ + 14 √K₂ + 24`.
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MIPStar

namespace BVY4

namespace L44

open SkewReal BVYStates GammaReal


section Abstract

variable {R X Y : Type*} [Fintype R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The averaging step of `claim:good-i-2`, abstractly: if pointwise
`F ≤ T_V + T_U + 2 s T_W + (4|g₁| + |g₁(⊥,y)| + |g₁(x,⊥)| + 2 s (|g₂| + |g₂(x,⊥)|))` and
`0 ≤ F ≤ 2`, then `𝔼_{R∼p} 𝔼_μ F` is at most `(2 + 2s) B + 4 ‖q - p‖ + (4 + 2α⁻¹) √N₁ +
2 s (1 + α⁻¹) √N₂`, where `B` bounds the three `T`-averages under `p` and `N₁`, `N₂` bound the
mean squares of `g₁`, `g₂` under `q`. The error terms are capped at `2` before the change of
measure from `p` to `q`. -/
theorem good_i_abstract {μ : X → Y → ℝ} {p q : R → ℝ} {α s Bd N₁ N₂ : ℝ} {x₀ : X} {y₀ : Y}
    (hμ : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y ≤ 1) (hp : ∀ r, 0 ≤ p r)
    (hq : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r ≤ 1) (hα : 0 < α)
    (hμx : ∀ y, μ x₀ y = α * ∑ x, μ x y) (hμy : ∀ x, μ x y₀ = α * ∑ y, μ x y) (hs : 0 ≤ s)
    (F : R → X → Y → ℝ) (TU : R → X → ℝ) (TV : R → Y → ℝ) (TW : R → X → Y → ℝ)
    (g₁ g₂ : R → X → Y → ℝ) (hF2 : ∀ r x y, F r x y ≤ 2)
    (hTU : ∀ r x, 0 ≤ TU r x) (hTV : ∀ r y, 0 ≤ TV r y) (hTW : ∀ r x y, 0 ≤ TW r x y)
    (hF : ∀ r x y, F r x y ≤ TV r y + TU r x + 2 * s * TW r x y +
      (4 * |g₁ r x y| + |g₁ r x₀ y| + |g₁ r x y₀| + 2 * s * (|g₂ r x y| + |g₂ r x y₀|)))
    (hBU : ∑ r, p r * ∑ x, (∑ y, μ x y) * TU r x ≤ Bd)
    (hBV : ∑ r, p r * ∑ y, (∑ x, μ x y) * TV r y ≤ Bd) (hBW : Lw μ p TW ≤ Bd)
    (hN₁ : ∑ x, ∑ y, μ x y * ∑ r, q r * g₁ r x y ^ 2 ≤ N₁)
    (hN₂ : ∑ x, ∑ y, μ x y * ∑ r, q r * g₂ r x y ^ 2 ≤ N₂) :
    Lw μ p F ≤ (2 + 2 * s) * Bd + 4 * tvDist q p + (4 + 2 * α⁻¹) * √N₁ +
      2 * s * (1 + α⁻¹) * √N₂ := by
  obtain ⟨T, hT⟩ : ∃ T : R → X → Y → ℝ,
      T = fun r x y => TV r y + TU r x + 2 * s * TW r x y := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : R → X → Y → ℝ, E = fun r x y =>
      4 * |g₁ r x y| + |g₁ r x₀ y| + |g₁ r x y₀| + 2 * s * (|g₂ r x y| + |g₂ r x y₀|) :=
    ⟨_, rfl⟩
  have hTe : ∀ r x y, T r x y = TV r y + TU r x + 2 * s * TW r x y := fun r x y => by rw [hT]
  have hEe : ∀ r x y, E r x y =
      4 * |g₁ r x y| + |g₁ r x₀ y| + |g₁ r x y₀| + 2 * s * (|g₂ r x y| + |g₂ r x y₀|) :=
    fun r x y => by rw [hE]
  have hT0 : ∀ r x y, 0 ≤ T r x y := fun r x y => by
    have := mul_nonneg (mul_nonneg zero_le_two hs) (hTW r x y)
    rw [hTe]; linarith [hTU r x, hTV r y]
  have hE0 : ∀ r x y, 0 ≤ E r x y := fun r x y => by
    have := mul_nonneg (mul_nonneg zero_le_two hs)
      (add_nonneg (abs_nonneg (g₂ r x y)) (abs_nonneg (g₂ r x y₀)))
    rw [hEe]; linarith [abs_nonneg (g₁ r x y), abs_nonneg (g₁ r x₀ y), abs_nonneg (g₁ r x y₀)]
  have hFTM : ∀ r x y, F r x y ≤ T r x y + min 2 (E r x y) := fun r x y => by
    rcases le_total 2 (E r x y) with h | h
    · rw [min_eq_left h]; linarith [hF2 r x y, hT0 r x y]
    · rw [min_eq_right h, hTe, hEe]; exact hF r x y
  have step1 : Lw μ p F ≤ Lw μ p T + Lw μ p (fun r x y => min 2 (E r x y)) :=
    (Lw_mono hμ hp hFTM).trans (Lw_add μ p T fun r x y => min 2 (E r x y)).le
  -- the `T` part
  have hTb : Lw μ p T ≤ (2 + 2 * s) * Bd := by
    have hW2 := mul_le_mul_of_nonneg_left hBW (mul_nonneg zero_le_two hs)
    rw [hT, Lw_add, Lw_add, Lw_mul, Lw_snd, Lw_fst]
    linarith
  -- change of measure
  have h0 : ∀ r, 0 ≤ ∑ x, ∑ y, μ x y * min 2 (E r x y) := fun r =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hμ x y) (le_min zero_le_two (hE0 r x y))
  have h2 : ∀ r, ∑ x, ∑ y, μ x y * min 2 (E r x y) ≤ 2 := fun r => by
    calc ∑ x, ∑ y, μ x y * min 2 (E r x y) ≤ ∑ x, ∑ y, μ x y * 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (min_le_left _ _) (hμ x y)
      _ = (∑ x, ∑ y, μ x y) * 2 := by simp only [Finset.sum_mul]
      _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right hμ1 zero_le_two
      _ = 2 := one_mul 2
  have hch := Lw_change μ p q (fun r x y => min 2 (E r x y)) h0 h2
  have hME : Lw μ q (fun r x y => min 2 (E r x y)) ≤ Lw μ q E :=
    Lw_mono hμ hq fun r x y => min_le_right _ _
  -- the `E` part
  have hEx : Lw μ q E = 4 * Lw μ q (fun r x y => |g₁ r x y|) +
      Lw μ q (fun r _ y => |g₁ r x₀ y|) + Lw μ q (fun r x _ => |g₁ r x y₀|) +
      2 * s * (Lw μ q (fun r x y => |g₂ r x y|) + Lw μ q (fun r x _ => |g₂ r x y₀|)) := by
    rw [hE, Lw_add, Lw_add, Lw_add, Lw_mul, Lw_mul, Lw_add]
  have ha1 : Lw μ q (fun r x y => |g₁ r x y|) ≤ √N₁ :=
    (Lw_abs_le_sqrt hμ hq hμ1 hq1 g₁).trans
      (Real.sqrt_le_sqrt (by rw [Lw_swap]; exact hN₁))
  have hb1 : Lw μ q (fun r x y => |g₂ r x y|) ≤ √N₂ :=
    (Lw_abs_le_sqrt hμ hq hμ1 hq1 g₂).trans
      (Real.sqrt_le_sqrt (by rw [Lw_swap]; exact hN₂))
  have ha2 : Lw μ q (fun r _ y => |g₁ r x₀ y|) ≤ α⁻¹ * Lw μ q (fun r x y => |g₁ r x y|) :=
    Lw_anchor_left hμ hq hα hμx (φ := fun r x y => |g₁ r x y|) fun _ _ _ => abs_nonneg _
  have ha3 : Lw μ q (fun r x _ => |g₁ r x y₀|) ≤ α⁻¹ * Lw μ q (fun r x y => |g₁ r x y|) :=
    Lw_anchor_right hμ hq hα hμy (φ := fun r x y => |g₁ r x y|) fun _ _ _ => abs_nonneg _
  have hb2 : Lw μ q (fun r x _ => |g₂ r x y₀|) ≤ α⁻¹ * Lw μ q (fun r x y => |g₂ r x y|) :=
    Lw_anchor_right hμ hq hα hμy (φ := fun r x y => |g₂ r x y|) fun _ _ _ => abs_nonneg _
  have hαi : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  have ha1' := mul_le_mul_of_nonneg_left ha1 hαi
  have hb1' := mul_le_mul_of_nonneg_left hb1 hαi
  have hsb : s * (Lw μ q (fun r x y => |g₂ r x y|) + Lw μ q (fun r x _ => |g₂ r x y₀|)) ≤
      s * (√N₂ + α⁻¹ * √N₂) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  rw [tvDist_comm] at hch
  linarith

end Abstract

section PerI

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  {St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ι ι}

/-- `δ ≥ 0` (`eq:delta`): `P(W_C) ≤ 1` and `log₂(|A||B|) ≥ 0`. -/
theorem deltaC_nonneg_L44 (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hW : 0 < probWC C G α x₀ y₀ St.corr) :
    0 ≤ deltaC C G α x₀ y₀ St.corr := by
  have hp1 : probWC C G α x₀ y₀ St.corr ≤ 1 := by
    rw [← pW_eq_probWC C hG hα0 hα1 St.corr_isProb]
    have e := pW_eq_probWC C hG hα0 hα1 St.corr_isProb
    exact (realSetup C hG hα0 hα1 St.corr_isProb).hol.pW_le_one (lt_of_lt_of_eq hW e.symm)
  have hlog : ∀ a b : ℕ, 0 ≤ Real.logb 2 ((a : ℝ) * b) := by
    intro a b
    rw [← Nat.cast_mul]
    rcases Nat.eq_zero_or_pos (a * b) with h | h
    · simp [h]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  unfold deltaC
  refine mul_nonneg (by positivity) (add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (hlog _ _)))
  refine Real.logb_nonneg one_lt_two ?_
  rw [le_div_iff₀ hW]; linarith

/-- `A_{ω_{-i}, s}(a_C) ⪰ 0`. -/
theorem opA_posSemidef_L44 (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (s : X) : (opA G α x₀ C St r s).PosSemidef :=
  avgOp_posSemidef _ (fun x => pX_nonneg _ _ hα0 hα1 s x) _ fun x =>
    margOp_posSemidef _ _ (St.alice x).posSemidef _

/-- `B_{ω_{-i}, y}(b_C) ⪰ 0`. -/
theorem opB_posSemidef_L44 (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (y : Y) : (opB G α x₀ y₀ C St r y).PosSemidef :=
  avgOp_posSemidef _ (fun y' => qY_nonneg _ _ hα0 hα1 y y') _ fun y' =>
    margOp_posSemidef _ _ (St.bob y').posSemidef _

/-- BVY `claim:good-i-2` (lines 1500–1560) averaged over `R_{-i} | W_C` and `XY ∼ μ`: for an
index `i` and unitaries `U_{r,x}`, `V_{r,y}`, `V_{r,x,y}` meeting the three bounds of
`lem:unitary_bounds` with right-hand side `Bd`, and the two bounds of `lem:norms-are-close` with
right-hand sides `N₁`, `N₂`, the error of `U_{r,x} ⊗ V_{r,y}` is at most
`(2 + 2η^{-1/2}) Bd + 4 ‖P_{R|⊥⊥} - P_R‖ + (4 + 2α⁻¹) √N₁ + 2η^{-1/2} (1 + α⁻¹) √N₂`. -/
theorem good_i_bound (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hW : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C)
    (U : RR C X Y A B i → X → Matrix.unitaryGroup ι ℂ)
    (V : RR C X Y A B i → Y → Matrix.unitaryGroup ι ℂ)
    (W : RR C X Y A B i → X → Y → Matrix.unitaryGroup ι ℂ) {Bd N₁ N₂ : ℝ}
    (hU : ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, G.μX x *
          vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
              phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y₀) ≤ Bd)
    (hV : ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ y, G.μY y *
          vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
              phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x₀ y) ≤ Bd)
    (hWb : ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
          vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (W r x y : Matrix ι ι ℂ)) *ᵥ
              phiTbx G α x₀ y₀ C St r x y - phiTbx G α x₀ y₀ C St r x y₀) ≤ Bd)
    (hN₁ : ∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
          (1 - gam G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤ N₁)
    (hN₂ : ∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
          (1 - gamBx G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤ N₂) :
    ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
          phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y) ≤
      (2 + 2 * √((Game.eta α)⁻¹)) * Bd +
        4 * tvDist (lawRbot G α x₀ y₀ C hG hα0 hα1 St i) (lawR G α x₀ y₀ C hG hα0 hα1 St i) +
        (4 + 2 * α⁻¹) * √N₁ + 2 * √((Game.eta α)⁻¹) * (1 + α⁻¹) * √N₂ := by
  have hW' : 0 < (realSetup C hG hα0 hα1 St.corr_isProb).pW :=
    lt_of_lt_of_eq hW (pW_eq_probWC C hG hα0 hα1 St.corr_isProb).symm
  have hη0 : 0 < Game.eta α := by unfold Game.eta; linarith
  have hη : Game.eta α ≤ 1 / 2 := by unfold Game.eta; linarith
  have hN₁' : ∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
      (1 - gam G α x₀ y₀ C St r x y * (gam G α x₀ y₀ C St r x₀ y₀)⁻¹) ^ 2 ≤ N₁ := by
    simpa only [div_eq_mul_inv] using hN₁
  have hN₂' : ∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
      (1 - gamBx G α x₀ y₀ C St r x y * (gam G α x₀ y₀ C St r x₀ y₀)⁻¹) ^ 2 ≤ N₂ := by
    simpa only [div_eq_mul_inv] using hN₂
  refine good_i_abstract (μ := G.μ) (x₀ := x₀) (y₀ := y₀) G.μ_nonneg G.sum_μ_le_one
    (lawR_nonneg hW i) (lawRbot_nonneg hW i) (Skew.SkewSetup.sum_condRQ_le hW' i (x₀, y₀))
    hα0 hG.μ_left hG.μ_right (Real.sqrt_nonneg _)
    (fun r x y => vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
          phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y))
    (fun r x => vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
              phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y₀))
    (fun r y => vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
              phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x₀ y))
    (fun r x y => vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (W r x y : Matrix ι ι ℂ)) *ᵥ
              phiTbx G α x₀ y₀ C St r x y - phiTbx G α x₀ y₀ C St r x y₀))
    (fun r x y => 1 - gam G α x₀ y₀ C St r x y * (gam G α x₀ y₀ C St r x₀ y₀)⁻¹)
    (fun r x y => 1 - gamBx G α x₀ y₀ C St r x y * (gam G α x₀ y₀ C St r x₀ y₀)⁻¹)
    (fun r x y => ?_) (fun _ _ => vnorm_nonneg _) (fun _ _ => vnorm_nonneg _)
    (fun _ _ _ => vnorm_nonneg _) (fun r x y => ?_) hU hV hWb hN₁' hN₂'
  · refine (vnorm_sub_le' _ _).trans ?_
    rw [vnorm_kron_unitary]
    have h1 : vnorm (phiT G α x₀ y₀ C St r x₀ y₀) ≤ 1 := vnorm_phiTilde_le _ _ _
    have h2 : vnorm (phiT G α x₀ y₀ C St r x y) ≤ 1 := vnorm_phiTilde_le _ _ _
    linarith
  · exact claim_good_i_2_pointwise (opB G α x₀ y₀ C St r y₀) (opB G α x₀ y₀ C St r y) hη0 hη
      (opA_posSemidef_L44 hα0 hα1 r x₀) (opA_posSemidef_L44 hα0 hα1 r x) (U r x) (V r y)
      (W r x y) St.ψ

/-- Every error term of `prop:local_unitaries` is at most `2`: both vectors are unit or zero. -/
theorem vnorm_err_le_two_L44 {i : COut C} (r : RR C X Y A B i) (x : X) (y : Y)
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup ι ℂ) :
    vnorm (((U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ)) *ᵥ
      phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y) ≤ 2 := by
  refine (vnorm_sub_le' _ _).trans ?_
  rw [vnorm_kron_unitary]
  have h1 : vnorm (phiT G α x₀ y₀ C St r x₀ y₀) ≤ 1 := vnorm_phiTilde_le _ _ _
  have h2 : vnorm (phiT G α x₀ y₀ C St r x y) ≤ 1 := vnorm_phiTilde_le _ _ _
  linarith

/-- The error of any unitaries at a single index `i` is at most `2` (used for bad `i`). -/
theorem err_le_two_L44 (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hW : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C)
    (U : RR C X Y A B i → X → Matrix.unitaryGroup ι ℂ)
    (V : RR C X Y A B i → Y → Matrix.unitaryGroup ι ℂ) :
    ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
          phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y) ≤ 2 := by
  have hle := Lw_mono (μ := G.μ) G.μ_nonneg (lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i)
    (φ := fun r x y => vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
          phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y))
    (ψ := fun _ _ _ => 2 * 1) fun r x y => by
      rw [mul_one]; exact vnorm_err_le_two_L44 r x y (U r x) (V r y)
  rw [Lw_mul] at hle
  have h1 := Lw_one_le G.μ_nonneg (lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i)
    G.sum_μ_le_one (sum_lawR (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i).le
  exact hle.trans (by linarith)

end PerI

/-- A filtered "bad set" bound yields a set containing every bad index, of the same size. -/
theorem exists_bad_set_L44 {T : Type*} [Fintype T] {P : T → Prop} {c : ℝ}
    {_ : DecidablePred fun i => ¬ P i}
    (h : ((Finset.univ.filter fun i => ¬ P i).card : ℝ) ≤ c) :
    ∃ S : Finset T, (S.card : ℝ) ≤ c ∧ ∀ i, ¬ P i → i ∈ S :=
  ⟨_, h, fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- The arithmetic of `prop:local_unitaries` for `δ < 1`: with `d = δ^{1/16}` and
`u = α^{-1/2}`, every term is at most a constant times `d u⁶ = δ^{1/16}/α³`. -/
theorem numerics_L44 {K₁ K₂ α δ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hα0 : 0 < α)
    (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    2 * (K₁ * δ ^ (1 / 16 : ℝ) + K₂ * δ ^ (1 / 4 : ℝ)) +
        ((2 + 2 * √((Game.eta α)⁻¹)) * (K₁ * δ ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ)) +
          (4 + 2 * α⁻¹) * √(K₂ * δ ^ (1 / 4 : ℝ) / α ^ 2) +
          2 * √((Game.eta α)⁻¹) * (1 + α⁻¹) * √(K₂ * δ ^ (1 / 4 : ℝ) / α ^ 3)) +
        4 * (6 * √δ / α ^ 2) ≤
      (8 * K₁ + 2 * K₂ + 14 * √K₂ + 24) * δ ^ (1 / 16 : ℝ) / α ^ 3 := by
  set d := δ ^ (1 / 16 : ℝ) with hd
  set s := √((Game.eta α)⁻¹) with hsdef
  set u := (√α)⁻¹ with hu
  have hd0 : 0 ≤ d := Real.rpow_nonneg hδ0 _
  have hd1 : d ≤ 1 := Real.rpow_le_one hδ0 hδ1.le (by norm_num)
  have he : δ ^ (1 / 4 : ℝ) = d ^ 4 := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hδ0]; norm_num
  have hsq : √δ = d ^ 8 := by
    rw [Real.sqrt_eq_rpow, hd, ← Real.rpow_natCast, ← Real.rpow_mul hδ0]; norm_num
  have hαinv : α⁻¹ = u ^ 2 := by rw [hu, inv_pow, Real.sq_sqrt hα0.le]
  have hu1 : 1 ≤ u := (one_le_inv₀ (Real.sqrt_pos.mpr hα0)).mpr (Real.sqrt_le_one.mpr hα1.le)
  have hu0 : 0 ≤ u := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ≤ 2 * u := by
    have h : (Game.eta α)⁻¹ ≤ (2 * u) ^ 2 := by
      rw [show Game.eta α = α / 2 from rfl, inv_div, div_eq_mul_inv, hαinv]
      nlinarith [sq_nonneg u]
    calc s ≤ √((2 * u) ^ 2) := Real.sqrt_le_sqrt h
      _ = 2 * u := Real.sqrt_sq (by linarith)
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have hu26 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu36 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu46 : u ^ 4 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu6 : 1 ≤ u ^ 6 := one_le_pow₀ hu1
  have hd2 : d ^ 2 ≤ d := pow_le_of_le_one hd0 hd1 (by norm_num)
  have hd4 : d ^ 4 ≤ d := pow_le_of_le_one hd0 hd1 (by norm_num)
  have hd8 : d ^ 8 ≤ d := pow_le_of_le_one hd0 hd1 (by norm_num)
  have hsK : 0 ≤ √K₂ := Real.sqrt_nonneg _
  -- the five kinds of term
  have hT1 : K₁ * d ≤ K₁ * d * u ^ 6 :=
    le_mul_of_one_le_right (mul_nonneg hK₁.le hd0) hu6
  have hT2 : K₂ * δ ^ (1 / 4 : ℝ) ≤ K₂ * d * u ^ 6 := by
    rw [he]
    calc K₂ * d ^ 4 ≤ K₂ * d := mul_le_mul_of_nonneg_left hd4 hK₂.le
      _ ≤ K₂ * d * u ^ 6 := le_mul_of_one_le_right (mul_nonneg hK₂.le hd0) hu6
  have hB : K₁ * d / α ^ (5 / 4 : ℝ) ≤ K₁ * d * u ^ 4 := by
    have h1 : α ^ (2 : ℝ) ≤ α ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hα0 hα1.le (by norm_num)
    rw [Real.rpow_two] at h1
    calc K₁ * d / α ^ (5 / 4 : ℝ) ≤ K₁ * d / α ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hK₁.le hd0) (by positivity) h1
      _ = K₁ * d * u ^ 4 := by rw [div_eq_mul_inv, ← inv_pow, hαinv]; ring
  have hB0 : 0 ≤ K₁ * d / α ^ (5 / 4 : ℝ) :=
    div_nonneg (mul_nonneg hK₁.le hd0) (Real.rpow_nonneg hα0.le _)
  have hT3 : (2 + 2 * s) * (K₁ * d / α ^ (5 / 4 : ℝ)) ≤ 6 * K₁ * d * u ^ 6 := by
    have h26 : 2 + 2 * s ≤ 6 * u ^ 2 := by nlinarith
    calc (2 + 2 * s) * (K₁ * d / α ^ (5 / 4 : ℝ)) ≤ (6 * u ^ 2) * (K₁ * d * u ^ 4) :=
          mul_le_mul h26 hB hB0 (by positivity)
      _ = 6 * K₁ * d * u ^ 6 := by ring
  have hN1 : √(K₂ * δ ^ (1 / 4 : ℝ) / α ^ 2) = √K₂ * (d ^ 2 * u ^ 2) := by
    have h : K₂ * δ ^ (1 / 4 : ℝ) / α ^ 2 = K₂ * (d ^ 2 * u ^ 2) ^ 2 := by
      rw [he, div_eq_mul_inv, ← inv_pow, hαinv]; ring
    rw [h, Real.sqrt_mul hK₂.le, Real.sqrt_sq (by positivity)]
  have hN2 : √(K₂ * δ ^ (1 / 4 : ℝ) / α ^ 3) = √K₂ * (d ^ 2 * u ^ 3) := by
    have h : K₂ * δ ^ (1 / 4 : ℝ) / α ^ 3 = K₂ * (d ^ 2 * u ^ 3) ^ 2 := by
      rw [he, div_eq_mul_inv, ← inv_pow, hαinv]; ring
    rw [h, Real.sqrt_mul hK₂.le, Real.sqrt_sq (by positivity)]
  have hT4 : (4 + 2 * α⁻¹) * √(K₂ * δ ^ (1 / 4 : ℝ) / α ^ 2) ≤ 6 * √K₂ * d * u ^ 6 := by
    rw [hN1, hαinv]
    have hA : (4 + 2 * u ^ 2) * u ^ 2 ≤ 6 * u ^ 6 := by nlinarith
    calc (4 + 2 * u ^ 2) * (√K₂ * (d ^ 2 * u ^ 2)) = ((4 + 2 * u ^ 2) * u ^ 2) * (√K₂ * d ^ 2) :=
          by ring
      _ ≤ (6 * u ^ 6) * (√K₂ * d) :=
          mul_le_mul hA (mul_le_mul_of_nonneg_left hd2 hsK) (by positivity) (by positivity)
      _ = 6 * √K₂ * d * u ^ 6 := by ring
  have hT5 : 2 * s * (1 + α⁻¹) * √(K₂ * δ ^ (1 / 4 : ℝ) / α ^ 3) ≤ 8 * √K₂ * d * u ^ 6 := by
    rw [hN2, hαinv]
    have hA : s * (1 + u ^ 2) ≤ 2 * u * (2 * u ^ 2) :=
      mul_le_mul hs (by linarith) (by positivity) (by positivity)
    have hA' : s * (1 + u ^ 2) * u ^ 3 ≤ 4 * u ^ 6 := by
      calc s * (1 + u ^ 2) * u ^ 3 ≤ 2 * u * (2 * u ^ 2) * u ^ 3 :=
            mul_le_mul_of_nonneg_right hA (by positivity)
        _ = 4 * u ^ 6 := by ring
    calc 2 * s * (1 + u ^ 2) * (√K₂ * (d ^ 2 * u ^ 3)) =
          (s * (1 + u ^ 2) * u ^ 3) * (2 * √K₂ * d ^ 2) := by ring
      _ ≤ (4 * u ^ 6) * (2 * √K₂ * d) :=
          mul_le_mul hA' (mul_le_mul_of_nonneg_left hd2 (by positivity)) (by positivity)
            (by positivity)
      _ = 8 * √K₂ * d * u ^ 6 := by ring
  have hT6 : 4 * (6 * √δ / α ^ 2) ≤ 24 * d * u ^ 6 := by
    rw [hsq, div_eq_mul_inv, ← inv_pow, hαinv]
    calc 4 * (6 * d ^ 8 * (u ^ 2) ^ 2) = 24 * (d ^ 8 * u ^ 4) := by ring
      _ ≤ 24 * (d * u ^ 6) := by
          gcongr
      _ = 24 * d * u ^ 6 := by ring
  have hR : (8 * K₁ + 2 * K₂ + 14 * √K₂ + 24) * d / α ^ 3 =
      (8 * K₁ + 2 * K₂ + 14 * √K₂ + 24) * d * u ^ 6 := by
    rw [div_eq_mul_inv, ← inv_pow, hαinv]; ring
  rw [hR]
  nlinarith

/-- BVY `prop:local_unitaries` (line 895) from `lem:unitary_bounds` (constant `K₁`) and
`lem:norms-are-close` (constant `K₂`), with constant `K = 8 K₁ + 2 K₂ + 14 √K₂ + 24`.
For each `i` good for both lemmas the unitaries are those of `lem:unitary_bounds` and
`good_i_bound` applies; for the other `i` (at most `(K₁ δ^{1/16} + K₂ δ^{1/4}) m` of them) any
unitaries have error `≤ 2`; `avgI_tvDist_lawRbot_lawR` bounds the change-of-measure term. -/
theorem localUnitaries_of : UnitaryBounds → NormsAreClose → LocalUnitaries := by
  rintro ⟨K₁, hK₁, hUB⟩ ⟨K₂, hK₂, hNC⟩
  refine ⟨8 * K₁ + 2 * K₂ + 14 * √K₂ + 24, by positivity, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ ι _ _ G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym
  obtain ⟨SU, hSUc, hSU⟩ := exists_bad_set_L44
    (hUB X Y A B ι G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym)
  obtain ⟨SN, hSNc, hSN⟩ := exists_bad_set_L44
    (hNC X Y A B ι G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym)
  set δ := deltaC C G α x₀ y₀ St.corr with hδ
  have hδ0 : 0 ≤ δ := deltaC_nonneg_L44 hG hα0 hα1 hW
  set s := √((Game.eta α)⁻¹) with hs
  set Bd := K₁ * δ ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ) with hBd
  set N₁ := K₂ * δ ^ (1 / 4 : ℝ) / α ^ 2 with hN₁
  set N₂ := K₂ * δ ^ (1 / 4 : ℝ) / α ^ 3 with hN₂
  set Cg := (2 + 2 * s) * Bd + (4 + 2 * α⁻¹) * √N₁ + 2 * s * (1 + α⁻¹) * √N₂ with hCg
  have hBd0 : 0 ≤ Bd := div_nonneg (mul_nonneg hK₁.le (Real.rpow_nonneg hδ0 _))
    (Real.rpow_nonneg hα0.le _)
  have hαi : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hCg0 : 0 ≤ Cg := by
    have := Real.sqrt_nonneg N₁; have := Real.sqrt_nonneg N₂; have := Real.sqrt_nonneg s
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    rw [hCg]; positivity
  have key : ∀ i : COut C, ∃ (U : RR C X Y A B i → X → Matrix.unitaryGroup ι ℂ)
      (V : RR C X Y A B i → Y → Matrix.unitaryGroup ι ℂ),
      ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
          phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y) ≤
        (if i ∈ SU ∪ SN then 2 else 0) + Cg +
          4 * tvDist (lawRbot G α x₀ y₀ C hG hα0 hα1 St i) (lawR G α x₀ y₀ C hG hα0 hα1 St i) := by
    intro i
    have htv := tvDist_nonneg (lawRbot G α x₀ y₀ C hG hα0 hα1 St i)
      (lawR G α x₀ y₀ C hG hα0 hα1 St i)
    by_cases hi : i ∈ SU ∪ SN
    · refine ⟨fun _ _ => 1, fun _ _ => 1, ?_⟩
      rw [if_pos hi]
      have := err_le_two_L44 hG hα0 hα1 hW i (fun _ _ => 1) (fun _ _ => 1)
      linarith
    · rw [Finset.mem_union, not_or] at hi
      have hu : _ := by_contra fun h => hi.1 (hSU i h)
      have hn : _ := by_contra fun h => hi.2 (hSN i h)
      obtain ⟨U, V, W, h1, h2, h3⟩ := hu
      obtain ⟨n1, n2⟩ := hn
      refine ⟨U, V, ?_⟩
      rw [if_neg (by rw [Finset.mem_union, not_or]; exact hi), zero_add]
      have := good_i_bound hG hα0 hα1 hW i U V W h1 h2 h3 n1 n2
      linarith
  choose U V hUV using key
  refine ⟨U, V, ?_⟩
  have hle : luErr G α x₀ y₀ C hG hα0 hα1 St (fun i r x => (U i r x : Matrix ι ι ℂ))
      (fun i r y => (V i r y : Matrix ι ι ℂ)) ≤
      avgI C (fun i => (if i ∈ SU ∪ SN then (2 : ℝ) else 0) + Cg +
        4 * tvDist (lawRbot G α x₀ y₀ C hG hα0 hα1 St i) (lawR G α x₀ y₀ C hG hα0 hα1 St i)) :=
    avgI_mono C fun i => hUV i
  rw [avgI_add, avgI_add, avgI_const C hm, avgI_const_mul] at hle
  have htv := avgI_tvDist_lawRbot_lawR (hG := hG) (hα0 := hα0) (hα1 := hα1) hm hW
  have hm0 : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by
    have := Nat.sub_pos_of_lt hm; exact_mod_cast this
  have hite : avgI C (fun i => if i ∈ SU ∪ SN then (2 : ℝ) else 0) ≤
      2 * (K₁ * δ ^ (1 / 16 : ℝ) + K₂ * δ ^ (1 / 4 : ℝ)) := by
    unfold avgI
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, one_div,
      inv_mul_le_iff₀ hm0]
    have hcS : ((SU ∪ SN).card : ℝ) ≤ SU.card + SN.card := by
      exact_mod_cast Finset.card_union_le _ _
    nlinarith
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · have := numerics_L44 hK₁ hK₂ hα0 hα1 hδ0 hδ1
    nlinarith
  · have h2 : luErr G α x₀ y₀ C hG hα0 hα1 St (fun i r x => (U i r x : Matrix ι ι ℂ))
        (fun i r y => (V i r y : Matrix ι ι ℂ)) ≤ 2 := by
      have := avgI_mono C (g := fun _ => (2 : ℝ))
        fun i => err_le_two_L44 hG hα0 hα1 hW i (U i) (V i)
      rw [avgI_const C hm] at this
      exact this
    have hd1 : 1 ≤ δ ^ (1 / 16 : ℝ) := Real.one_le_rpow hδ1 (by norm_num)
    have hα3 : α ^ 3 ≤ 1 := pow_le_one₀ hα0.le hα1.le
    have hα3p : 0 < α ^ 3 := by positivity
    rw [le_div_iff₀ hα3p]
    have hK : 24 ≤ 8 * K₁ + 2 * K₂ + 14 * √K₂ + 24 := by
      have := Real.sqrt_nonneg K₂; linarith
    nlinarith

end L44

end BVY4

end MIPStar
