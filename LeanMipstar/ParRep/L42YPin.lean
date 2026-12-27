import LeanMipstar.ParRep.L42YPer

/-!
# Pinsker and the change of weights for BVY `claim:xi-change-y` (lines 1176–1262)

Per coordinate `i ∉ C`:

* `gY i = 𝔼_{R_{-i}|W_C} 𝔼_{Ω_i|R_{-i}} 𝔼_{Y_i|R} d^Y` (and the mirror `gX`);
* `pinsker_orY`: `lawOR · 𝔼_{Y_i|R} d^Y / (2 ln 2) ≤ lawOR · I(Y_i;E_A)_{ξ_R}` (line 1180);
* `sum_lawOQR_fY`: `gY i = 𝔼_{P_{Ω_i Q_i R_{-i}|W_C}} d^Y`;
* `gY_le_four`: `gY i ≤ 4`;
* `hY_le`: `𝔼_{R_{-i}|W_C} 𝔼_μ d^Y_{r,(A,x),y} ≤ 4 𝔼_{P_{Ω_i Q_i} P_{R_{-i}|W_C}} d^Y`.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42.XiY

open SkewReal BVYStates GammaReal QInfo

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  {St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB}
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

/-- `𝔼_{R|W_C} 𝔼_{Y_i|R} d^Y` at coordinate `i`. -/
noncomputable def gY (i : COut C) : ℝ :=
  ∑ r, ∑ o, lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
    ∑ y, wYi G α x₀ y₀ C St r o y * dY G α x₀ y₀ C St r o y

/-- `𝔼_{R|W_C} 𝔼_{X_i|R} d^X` at coordinate `i`. -/
noncomputable def gX (i : COut C) : ℝ :=
  ∑ r, ∑ o, lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
    ∑ x, wXi G α x₀ y₀ C St r o x * dX G α x₀ y₀ C St r o x

variable (hW : 0 < probWC C G α x₀ y₀ St.corr)
include hW

theorem lawOR_nonneg (i : COut C) (o : X ⊕ Y) (r : RR C X Y A B i) :
    0 ≤ lawOR G α x₀ y₀ C hG hα0 hα1 St i o r := by
  have hW' : 0 < (realSetup C hG hα0 hα1 St.corr_isProb).pW := by
    rwa [pW_eq_probWC C hG hα0 hα1 St.corr_isProb]
  exact Finset.sum_nonneg fun q _ => Skew.SkewSetup.lawOQR_nonneg hW' i _

/-- BVY line 1180 at one value `(o, r)` of `R`: Pinsker, weighted by `P_{Ω_i R_{-i}|W_C}`. -/
theorem pinsker_orY (i : COut C) (o : X ⊕ Y) (r : RR C X Y A B i) :
    ((lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
        (∑ y, wYi G α x₀ y₀ C St r o y * dY G α x₀ y₀ C St r o y) / (2 * Real.log 2) : ℝ) :
        EReal) ≤
      (lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : EReal) * mutualInfo (xiYE G α x₀ y₀ C St r o) := by
  by_cases h0 : lawOR G α x₀ y₀ C hG hα0 hα1 St i o r = 0
  · simp [h0]
  have hs : ∑ y, ∑ x, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      lawOR G α x₀ y₀ C hG hα0 hα1 St i o r := by
    rw [lawOR, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [sum_x_lawOQR_eq_wY hG hα0 hα1, ← Finset.mul_sum] at hs
  have hsum : ∑ y, wYi G α x₀ y₀ C St r o y = 1 :=
    mul_left_cancel₀ h0 (hs.trans (mul_one _).symm)
  have hd : ∀ y, wYi G α x₀ y₀ C St r o y ≠ 0 → IsDensity (xiEA G α x₀ y₀ C St r o y) := by
    intro y hy
    rw [xiEA_eq hα0 hα1]
    refine dens_traceB_phiTilde (opAo_psd hα0 hα1 r o)
      (opB_psd_L42 (G := G) x₀ y₀ St hα0 hα1 r y) fun he => hy ?_
    simp [wYi, normW, he]
  have hp := cq_pinsker (wYi_nonneg hα0 hα1 r o) hsum hd
  rw [mul_div_assoc, EReal.coe_mul, Finset.sum_div]
  exact mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.2 (lawOR_nonneg hG hα0 hα1 hW i o r))

/-- The `λ` mirror of `pinsker_orY`. -/
theorem pinsker_orX (i : COut C) (o : X ⊕ Y) (r : RR C X Y A B i) :
    ((lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
        (∑ x, wXi G α x₀ y₀ C St r o x * dX G α x₀ y₀ C St r o x) / (2 * Real.log 2) : ℝ) :
        EReal) ≤
      (lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : EReal) * mutualInfo (lamXE G α x₀ y₀ C St r o) := by
  by_cases h0 : lawOR G α x₀ y₀ C hG hα0 hα1 St i o r = 0
  · simp [h0]
  have hs : ∑ x, ∑ y, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      lawOR G α x₀ y₀ C hG hα0 hα1 St i o r := by
    rw [lawOR, Fintype.sum_prod_type]
  simp only [sum_y_lawOQR_eq_wX hG hα0 hα1, ← Finset.mul_sum] at hs
  have hsum : ∑ x, wXi G α x₀ y₀ C St r o x = 1 :=
    mul_left_cancel₀ h0 (hs.trans (mul_one _).symm)
  have hd : ∀ x, wXi G α x₀ y₀ C St r o x ≠ 0 → IsDensity (lamEB G α x₀ y₀ C St r o x) := by
    intro x hx
    rw [lamEB_eq hα0 hα1]
    refine dens_traceA_phiTilde (opA_psd_L42 (G := G) x₀ St hα0 hα1 r x)
      (opBo_psd hα0 hα1 r o) fun he => hx ?_
    simp [wXi, normW, he]
  have hp := cq_pinsker (wXi_nonneg hα0 hα1 r o) hsum hd
  rw [mul_div_assoc, EReal.coe_mul, Finset.sum_div]
  exact mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.2 (lawOR_nonneg hG hα0 hα1 hW i o r))

/-- `gY i = 𝔼_{P_{Ω_i Q_i R_{-i}|W_C}} d^Y`. -/
theorem sum_lawOQR_fY (i : COut C) :
    ∑ p, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i p *
        dY G α x₀ y₀ C St p.2 p.1.1 p.1.2.2 = gY hG hα0 hα1 (St := St) i := by
  rw [gY, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [← Finset.sum_mul, sum_x_lawOQR_eq_wY hG hα0 hα1]
  ring

/-- `gX i = 𝔼_{P_{Ω_i Q_i R_{-i}|W_C}} d^X`. -/
theorem sum_lawOQR_fX (i : COut C) :
    ∑ p, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i p *
        dX G α x₀ y₀ C St p.2 p.1.1 p.1.2.1 = gX hG hα0 hα1 (St := St) i := by
  rw [gX, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← Finset.sum_mul, sum_y_lawOQR_eq_wX hG hα0 hα1]
  ring

theorem gY_le_four (i : COut C) : gY hG hα0 hα1 (St := St) i ≤ 4 := by
  have hb : ∀ r o, lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
      ∑ y, wYi G α x₀ y₀ C St r o y * dY G α x₀ y₀ C St r o y ≤
        4 * lawOR G α x₀ y₀ C hG hα0 hα1 St i o r := by
    intro r o
    have h1 : ∑ y, wYi G α x₀ y₀ C St r o y * dY G α x₀ y₀ C St r o y ≤ 4 :=
      calc _ ≤ ∑ y, wYi G α x₀ y₀ C St r o y * 4 :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (dY_le hα0 hα1 r o y) (wYi_nonneg hα0 hα1 r o y)
        _ ≤ 4 := by
            have h2 : ∑ y, wYi G α x₀ y₀ C St r o y ≤ 1 := sum_normW_le _
            rw [← Finset.sum_mul]; nlinarith
    nlinarith [lawOR_nonneg hG hα0 hα1 hW i o r]
  calc gY hG hα0 hα1 (St := St) i
      ≤ ∑ r, ∑ o, 4 * lawOR G α x₀ y₀ C hG hα0 hα1 St i o r :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun o _ => hb r o
    _ = 4 * ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r := by
        rw [Finset.mul_sum]; simp only [← Finset.mul_sum]; rfl
    _ = 4 := by rw [sum_lawR hW i, mul_one]

theorem gX_le_four (i : COut C) : gX hG hα0 hα1 (St := St) i ≤ 4 := by
  have hb : ∀ r o, lawOR G α x₀ y₀ C hG hα0 hα1 St i o r *
      ∑ x, wXi G α x₀ y₀ C St r o x * dX G α x₀ y₀ C St r o x ≤
        4 * lawOR G α x₀ y₀ C hG hα0 hα1 St i o r := by
    intro r o
    have h1 : ∑ x, wXi G α x₀ y₀ C St r o x * dX G α x₀ y₀ C St r o x ≤ 4 :=
      calc _ ≤ ∑ x, wXi G α x₀ y₀ C St r o x * 4 :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (dX_le hα0 hα1 r o x) (wXi_nonneg hα0 hα1 r o x)
        _ ≤ 4 := by
            have h2 : ∑ x, wXi G α x₀ y₀ C St r o x ≤ 1 := sum_normW_le _
            rw [← Finset.sum_mul]; nlinarith
    nlinarith [lawOR_nonneg hG hα0 hα1 hW i o r]
  calc gX hG hα0 hα1 (St := St) i
      ≤ ∑ r, ∑ o, 4 * lawOR G α x₀ y₀ C hG hα0 hα1 St i o r :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun o _ => hb r o
    _ = 4 * ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r := by
        rw [Finset.mul_sum]; simp only [← Finset.mul_sum]; rfl
    _ = 4 := by rw [sum_lawR hW i, mul_one]

end MIPStar.BVY4.L42.XiY
