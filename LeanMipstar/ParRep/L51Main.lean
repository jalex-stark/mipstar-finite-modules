import LeanMipstar.ParRep.L51Chain

/-!
# BVY `lem:anchorpr_main_lemma` (line 1648)

For each `i ∉ C`, with `Mid = P_{R|W} μ P_{AB|r,x,y}` (`pCond`, the paper's line 1610 law):

* quantum step (lines 1648–1680):
  `‖lawModel - Mid‖ ≤ 𝔼_{R|W} 𝔼_{XY} ‖(U ⊗ V) Φ̃_{r,⊥,⊥} - Φ̃_{r,x,y}‖`
  (`l51_tv_model_mid_le`, from `l51_sum_abs_qLaw_sub_pCond_le`);
* classical step (lines 1680–1703): `‖Mid - lawFull‖ ≤ ‖P_{R|W} μ - P_{XYR|W}‖`
  (`l51_tv_mid_full_le`), bounded by items 1, 3, 4 of `lem:classical_skew` (`l51_tv_chain`).

Averaging over `i` gives `luErr + 20 √δ / α²`, and `√δ/α² ≤ δ^{1/16}/α³` for `δ ≤ 1`;
for `δ > 1` the classical term is at most `1 ≤ δ^{1/16}/α³`.
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

namespace L51

open SkewReal BVYStates GammaReal Skew Skew.SkewSetup

section Section

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  {n : ℕ} {C : Finset (Fin n)}
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y}
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

/-- The classical term of the main lemma: `‖μ P_{R_{-i}|W_C} - P_{X_iY_iR_{-i}|W_C}‖`. -/
noncomputable def l51T2 (i : COut C) : ℝ :=
  tvDist (jointOf (realSetup C hG hα0 hα1 St.corr_isProb).νQ
      fun _ => l51LawR (realSetup C hG hα0 hα1 St.corr_isProb) i)
    (jointOf ((realSetup C hG hα0 hα1 St.corr_isProb).lawQ i)
      ((realSetup C hG hα0 hα1 St.corr_isProb).condRQ i))

theorem l51_lawR_eq_l51LawR (i : COut C) (r : RR C X Y A B i) :
    lawR G α x₀ y₀ C hG hα0 hα1 St i r =
      l51LawR (realSetup C hG hα0 hα1 St.corr_isProb) i r := rfl

/-- The per-`(x, y, r)` classical estimate (line 1610: `lawFull = P_{XYR|W} · pCond`). -/
theorem l51_sum_abs_mid_le (i : COut C) (x : X) (y : Y) (r : RR C X Y A B i) :
    ∑ a, ∑ b, |lawR G α x₀ y₀ C hG hα0 hα1 St i r * G.μ x y * pCond G α x₀ y₀ St r x y a b -
        lawFull G α x₀ y₀ C St i ((x, y), r, (a, b))| ≤
      |(realSetup C hG hα0 hα1 St.corr_isProb).νQ (x, y) *
          l51LawR (realSetup C hG hα0 hα1 St.corr_isProb) i r -
        ∑ o, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r)| := by
  have h : ∀ a b, lawFull G α x₀ y₀ C St i ((x, y), r, (a, b)) =
      (∑ o, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r)) *
        pCond G α x₀ y₀ St r x y a b := fun a b => by
    rw [lawFull_eq_mul_pCond St hG hα0 hα1, sum_lawOQR_eq St hG hα0 hα1]
  simp only [h, ← sub_mul, abs_mul, abs_of_nonneg (pCond_nonneg St hα0 hα1 r x y _ _),
    ← Finset.mul_sum]
  rw [realSetup_νQ C hG hα0 hα1 St.corr_isProb, l51_lawR_eq_l51LawR, mul_comm (G.μ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (sum_pCond_le St hα0 hα1 r x y)

/-- The midpoint law `P_{R|W}(r) μ(x,y) P_{AB|r,x,y}(a,b)`. -/
noncomputable def l51Mid (i : COut C) (p : (X × Y) × RR C X Y A B i × (A × B)) : ℝ :=
  lawR G α x₀ y₀ C hG hα0 hα1 St i p.2.1 * G.μ p.1.1 p.1.2 *
    pCond G α x₀ y₀ St p.2.1 p.1.1 p.1.2 p.2.2.1 p.2.2.2

/-- Classical step (lines 1680–1703). -/
theorem l51_tv_mid_full_le (hW' : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C) :
    tvDist (l51Mid St hG hα0 hα1 i) (lawFull G α x₀ y₀ C St i) ≤ l51T2 St hG hα0 hα1 i := by
  have hW : 0 < (realSetup C hG hα0 hα1 St.corr_isProb).pW := by
    rwa [pW_eq_probWC C hG hα0 hα1 St.corr_isProb]
  unfold l51T2 tvDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun q _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun r _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type]
  rw [jointOf, l51_jointOf_lawQ_condRQ hW]
  exact l51_sum_abs_mid_le St hG hα0 hα1 i q.1 q.2 r

/-- Quantum step (lines 1648–1680): `‖lawModel - Mid‖ ≤ 𝔼_{R|W} 𝔼_{XY} ‖(U ⊗ V) Φ̃_{r,⊥,⊥} -
Φ̃_{r,x,y}‖`, the `i`-th summand of `luErr`. -/
theorem l51_tv_model_mid_le (hW' : 0 < probWC C G α x₀ y₀ St.corr)
    (U : (i : COut C) → RR C X Y A B i → X → Matrix.unitaryGroup ιA ℂ)
    (V : (i : COut C) → RR C X Y A B i → Y → Matrix.unitaryGroup ιB ℂ) (i : COut C) :
    tvDist (lawModel G α x₀ y₀ C hG hα0 hα1 St i (fun i r x => (U i r x : Matrix ιA ιA ℂ))
        (fun i r y => (V i r y : Matrix ιB ιB ℂ))) (l51Mid St hG hα0 hα1 i) ≤
      ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        vnorm (((U i r x : Matrix ιA ιA ℂ) ⊗ₖ (V i r y : Matrix ιB ιB ℂ)) *ᵥ
          phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y) := by
  have hW : 0 < (realSetup C hG hα0 hα1 St.corr_isProb).pW := by
    rwa [pW_eq_probWC C hG hα0 hα1 St.corr_isProb]
  set F : X × Y → RR C X Y A B i → ℝ := fun q r => lawR G α x₀ y₀ C hG hα0 hα1 St i r *
    (G.μ q.1 q.2 * vnorm (((U i r q.1 : Matrix ιA ιA ℂ) ⊗ₖ (V i r q.2 : Matrix ιB ιB ℂ)) *ᵥ
      phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r q.1 q.2)) with hF
  have key : ∀ q r, ∑ ab : A × B, |lawModel G α x₀ y₀ C hG hα0 hα1 St i
      (fun i r x => (U i r x : Matrix ιA ιA ℂ)) (fun i r y => (V i r y : Matrix ιB ιB ℂ))
        (q, r, ab) - l51Mid St hG hα0 hα1 i (q, r, ab)| ≤ 2 * F q r := by
    intro q r
    have hLR : 0 ≤ lawR G α x₀ y₀ C hG hα0 hα1 St i r := l51_lawR_nonneg hW i r
    have hμ : 0 ≤ G.μ q.1 q.2 := G.μ_nonneg _ _
    rw [Fintype.sum_prod_type]
    simp only [lawModel, l51Mid, ← mul_sub, abs_mul, abs_of_nonneg hLR, abs_of_nonneg hμ,
      ← Finset.mul_sum]
    have h := l51_sum_abs_qLaw_sub_pCond_le (G := G) (x₀ := x₀) (y₀ := y₀) St hα0 hα1 r
      (U i r q.1) (V i r q.2) q.1 q.2
    calc _ ≤ lawR G α x₀ y₀ C hG hα0 hα1 St i r * G.μ q.1 q.2 * (2 * vnorm
          (((U i r q.1 : Matrix ιA ιA ℂ) ⊗ₖ (V i r q.2 : Matrix ιB ιB ℂ)) *ᵥ
            phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r q.1 q.2)) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg hLR hμ)
      _ = 2 * F q r := by rw [hF]; ring
  unfold tvDist
  calc _ = 1 / 2 * ∑ q : X × Y, ∑ r, ∑ ab : A × B, |lawModel G α x₀ y₀ C hG hα0 hα1 St i
          (fun i r x => (U i r x : Matrix ιA ιA ℂ)) (fun i r y => (V i r y : Matrix ιB ιB ℂ))
            (q, r, ab) - l51Mid St hG hα0 hα1 i (q, r, ab)| := by
        rw [Fintype.sum_prod_type]
        congr 1
        exact Finset.sum_congr rfl fun q _ => Fintype.sum_prod_type _
    _ ≤ 1 / 2 * ∑ q : X × Y, ∑ r, 2 * F q r := by
        gcongr with q _ r _
        exact key q r
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, hF, ← Finset.mul_sum, Fintype.sum_prod_type]
        ring

/-- The per-`i` estimate: `‖lawModel - lawFull‖ ≤ (luErr summand) + l51T2`. -/
theorem l51_tv_model_full_le (hW' : 0 < probWC C G α x₀ y₀ St.corr)
    (U : (i : COut C) → RR C X Y A B i → X → Matrix.unitaryGroup ιA ℂ)
    (V : (i : COut C) → RR C X Y A B i → Y → Matrix.unitaryGroup ιB ℂ) (i : COut C) :
    tvDist (lawModel G α x₀ y₀ C hG hα0 hα1 St i (fun i r x => (U i r x : Matrix ιA ιA ℂ))
        (fun i r y => (V i r y : Matrix ιB ιB ℂ))) (lawFull G α x₀ y₀ C St i) ≤
      (∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        vnorm (((U i r x : Matrix ιA ιA ℂ) ⊗ₖ (V i r y : Matrix ιB ιB ℂ)) *ᵥ
          phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y)) +
        l51T2 St hG hα0 hα1 i :=
  (tvDist_triangle _ (l51Mid St hG hα0 hα1 i) _).trans
    (add_le_add (l51_tv_model_mid_le St hG hα0 hα1 hW' U V i)
      (l51_tv_mid_full_le St hG hα0 hα1 hW' i))

/-- Items 1, 3, 4 of `lem:classical_skew` averaged: `𝔼_I l51T2 ≤ 20 √δ / α²`. -/
theorem l51_avg_T2_le (hm : C.card < n) (hW' : 0 < probWC C G α x₀ y₀ St.corr) :
    avgI C (l51T2 St hG hα0 hα1) ≤ 20 * √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 := by
  have hW : 0 < (realSetup C hG hα0 hα1 St.corr_isProb).pW := by
    rwa [pW_eq_probWC C hG hα0 hα1 St.corr_isProb]
  have h1 := real_skew_1 C hG hα0 hα1 St.corr_isProb hm hW'
  have h3 := real_skew_3 C hG hα0 hα1 St.corr_isProb hm hW'
  have h4 := real_skew_4 C hG hα0 hα1 St.corr_isProb hm hW'
  rw [← avgI_def] at h1 h3 h4
  have hc := avgI_mono (C := C) fun i => l51_tv_chain hW i
  rw [avgI_add, avgI_add] at hc
  have hα2 : 0 < α ^ 2 := by positivity
  have hα21 : α ^ 2 ≤ 1 := by nlinarith
  have hs : √(deltaC C G α x₀ y₀ St.corr) ≤ √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 :=
    le_div_self (Real.sqrt_nonneg _) hα2 hα21
  have e : 20 * √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 =
      6 * √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 + 13 * √(deltaC C G α x₀ y₀ St.corr) / α ^ 2
        + √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 := by ring
  have hq : (realSetup C hG hα0 hα1 St.corr_isProb).qbot = (x₀, y₀) := rfl
  rw [hq] at hc
  refine hc.trans ?_
  linarith

include hG hα0 hα1 in
/-- `δ ≥ 0` (`eq:delta`), copied from `L43Main.l43_deltaC_nonneg` (not imported). -/
theorem l51_deltaC_nonneg (hW : 0 < probWC C G α x₀ y₀ St.corr) :
    0 ≤ deltaC C G α x₀ y₀ St.corr := by
  have hcorr := St.corr_isProb
  have hp1 : probWC C G α x₀ y₀ St.corr ≤ 1 := by
    rw [probWC_eq C hG hα0 hα1]
    calc _ ≤ ∑ x, ∑ y, ∑ a, ∑ b, (G.pow n).μ x y * St.corr x y a b := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          refine mul_le_of_le_one_right
            (mul_nonneg ((G.pow n).μ_nonneg x y) (hcorr.nonneg x y a b)) ?_
          unfold winC; split_ifs <;> norm_num
      _ = ∑ x, ∑ y, (G.pow n).μ x y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [← Finset.mul_sum, hcorr.sum_eq_one x y, mul_one]
      _ ≤ 1 := (G.pow n).sum_μ_le_one
  have hl : 0 ≤ Real.logb 2 (1 / probWC C G α x₀ y₀ St.corr) :=
    Real.logb_nonneg one_lt_two (one_le_one_div hW hp1)
  have hc : 0 ≤ Real.logb 2 ((Fintype.card A * Fintype.card B : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card A * Fintype.card B) with h | h
    · simp [h]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  push_cast at hc
  unfold deltaC
  positivity

/-- `𝔼_I l51T2 ≤ 20 δ^{1/16} / α³`, from `l51_avg_T2_le` when `δ ≤ 1` and from
`l51T2 ≤ 1` when `δ > 1`. -/
theorem l51_avg_T2_le_rpow (hm : C.card < n) (hW' : 0 < probWC C G α x₀ y₀ St.corr) :
    avgI C (l51T2 St hG hα0 hα1) ≤
      20 * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ 3 := by
  have hW : 0 < (realSetup C hG hα0 hα1 St.corr_isProb).pW := by
    rwa [pW_eq_probWC C hG hα0 hα1 St.corr_isProb]
  have hδ := l51_deltaC_nonneg St hG hα0 hα1 hW'
  have hα3 : 0 < α ^ 3 := by positivity
  have hα32 : α ^ 3 ≤ α ^ 2 := pow_le_pow_of_le_one hα0.le hα1.le (by norm_num)
  have hα31 : α ^ 3 ≤ 1 := pow_le_one₀ hα0.le hα1.le
  rcases le_or_gt (deltaC C G α x₀ y₀ St.corr) 1 with hd | hd
  · have hs : √(deltaC C G α x₀ y₀ St.corr) ≤ deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge' hδ hd (by norm_num) (by norm_num)
    refine (l51_avg_T2_le St hG hα0 hα1 hm hW').trans ?_
    exact div_le_div₀ (by positivity) (by linarith) hα3 hα32
  · have h1 : avgI C (l51T2 St hG hα0 hα1) ≤ 1 := by
      rw [← avgI_const (C := C) hm 1]
      exact avgI_mono (C := C) fun i => l51_tv_chain_le_one hW i
    have hs : 1 ≤ deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) :=
      Real.one_le_rpow hd.le (by norm_num)
    rw [le_div_iff₀ hα3]
    nlinarith

end Section

/-- BVY `lem:anchorpr_main_lemma` (line 1648), with `β = K₀ + 20`:
`𝔼_I ‖P_{R|W_C} P_{XY} Q_{AB|r,x,y} - P_{X_i Y_i R_{-i} A_i B_i | W_C}‖ ≤ β δ^{1/16}/α³`
whenever the unitaries meet the `prop:local_unitaries` bound with constant `K₀`. -/
theorem mainLemma : MainLemma := by
  intro K₀ hK₀
  refine ⟨K₀ + 20, by linarith, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ ι _ _ G α x₀ y₀ n C hG hα0 hα1 St hm hW _ U V hlu
  have hper := l51_tv_model_full_le St hG hα0 hα1 hW U V
  refine (avgI_mono (C := C) hper).trans ?_
  rw [avgI_add]
  have h2 := l51_avg_T2_le_rpow St hG hα0 hα1 hm hW
  have e : (K₀ + 20) * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ 3 =
      K₀ * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ 3 +
        20 * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ 3 := by ring
  rw [e]
  exact add_le_add hlu h2

end L51

end BVY4

end MIPStar
