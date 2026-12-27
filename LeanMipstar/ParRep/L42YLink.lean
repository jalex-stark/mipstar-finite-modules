import LeanMipstar.ParRep.L42YCore
import LeanMipstar.ParRep.L42Purify
import LeanMipstar.ParRep.L42Uhlmann
import LeanMipstar.ParRep.L43Link

/-!
# The conditioned states of BVY `claim:xi-change-y` and their weights

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), lines 1166–1262.

* Generic facts on the reduced states of `Φ̃ = phiTilde S T ψ`: trace norm at most `1`, and a
  density whenever `⟨ψ| S ⊗ T |ψ⟩ ≠ 0`.
* `avgOp_noisy`: averaging over the `η`-noisy copy gives `A_{⊥/x}` (`eq:states-operators-3`).
* The link between the classical law and the cq-state weights: summing `X_i` out of
  `P_{Ω_i X_i Y_i R_{-i} | W_C}` gives `P_{Ω_i R_{-i} | W_C} · P_{Y_i | R, W_C}` (`sum_x_lawOQR`),
  and the mirror statement for `λ` (`sum_y_lawOQR`).
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42.XiY

open SkewReal BVYStates GammaReal QInfo

section Generic

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The trace norm of `tr_A |ψ⟩⟨ψ|` is `‖ψ‖²`. -/
theorem traceNorm_traceA_pure (ψ : ιA × ιB → ℂ) :
    traceNorm (traceA (pureState ψ)) = vnorm ψ ^ 2 := by
  have h := traceNorm_of_posSemidef (PosSemidef.traceA (pureState_posSemidef ψ))
  rw [trace_traceA, trace_pureState, dot_self_eq_vnorm_sq] at h
  exact_mod_cast h

/-- `‖tr_B |Φ̃⟩⟨Φ̃|‖₁ ≤ 1`. -/
theorem tn_traceB_phiTilde_le (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    traceNorm (traceB (pureState (phiTilde S T ψ))) ≤ 1 := by
  rw [traceNorm_traceB_pureState]
  by_cases h : gammaN S T ψ = 0
  · simp [phiTilde, h, vnorm_zero]
  · rw [vnorm_phiTilde S T ψ h]; norm_num

/-- `‖tr_A |Φ̃⟩⟨Φ̃|‖₁ ≤ 1`. -/
theorem tn_traceA_phiTilde_le (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    traceNorm (traceA (pureState (phiTilde S T ψ))) ≤ 1 := by
  rw [traceNorm_traceA_pure]
  by_cases h : gammaN S T ψ = 0
  · simp [phiTilde, h, vnorm_zero]
  · rw [vnorm_phiTilde S T ψ h]; norm_num

theorem gammaN_ne_zero_of {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) {ψ : ιA × ιB → ℂ} (h : expect ψ (S ⊗ₖ T) ≠ 0) : gammaN S T ψ ≠ 0 := by
  intro h0
  apply h
  rw [← gammaN_sq hS hT, h0]
  norm_num

/-- `tr_B |Φ̃⟩⟨Φ̃|` is a density when `⟨ψ| S ⊗ T |ψ⟩ ≠ 0`. -/
theorem dens_traceB_phiTilde {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) {ψ : ιA × ιB → ℂ} (h : expect ψ (S ⊗ₖ T) ≠ 0) :
    IsDensity (traceB (pureState (phiTilde S T ψ))) :=
  isDensity_traceB_pureState (vnorm_phiTilde S T ψ (gammaN_ne_zero_of hS hT h))

/-- `tr_A |Φ̃⟩⟨Φ̃|` is a density when `⟨ψ| S ⊗ T |ψ⟩ ≠ 0`. -/
theorem dens_traceA_phiTilde {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) {ψ : ιA × ιB → ℂ} (h : expect ψ (S ⊗ₖ T) ≠ 0) :
    IsDensity (traceA (pureState (phiTilde S T ψ))) := by
  have h1 := vnorm_phiTilde S T ψ (gammaN_ne_zero_of hS hT h)
  exact IsDensity.traceA (isDensity_pureState (by rw [dot_self_eq_vnorm_sq, h1]; simp))

/-- `⟨ψ| S ⊗ T |ψ⟩ ≥ 0` for positive semidefinite `S`, `T`. -/
theorem expect_kron_nonneg {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) (ψ : ιA × ιB → ℂ) : 0 ≤ expect ψ (S ⊗ₖ T) := by
  rw [← gammaN_sq hS hT]; exact sq_nonneg _

/-- Trace-norm triangle inequality for a finite weighted sum. -/
theorem tn_wsum_le {Z : Type*} [Fintype Z] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (ρ : Z → Matrix ι ι ℂ) :
    traceNorm (∑ z, (w z : ℂ) • ρ z) ≤ ∑ z, w z * traceNorm (ρ z) := by
  refine (Finset.le_sum_of_subadditive traceNorm traceNorm_zero.le traceNorm_add_le _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
  rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw z)]

/-- `‖ρ_y − ∑ w ρ‖₁² ≤ 4` for `‖ρ‖₁ ≤ 1` and sub-normalised weights. -/
theorem tn_sub_wsum_sq_le {Z : Type*} [Fintype Z] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z ≤ 1) (ρ : Z → Matrix ι ι ℂ)
    (hρ : ∀ z, traceNorm (ρ z) ≤ 1) (y : Z) :
    traceNorm (ρ y - ∑ z, (w z : ℂ) • ρ z) ^ 2 ≤ 4 := by
  have h1 : traceNorm (∑ z, (w z : ℂ) • ρ z) ≤ 1 := by
    refine (tn_wsum_le w hw ρ).trans ?_
    calc ∑ z, w z * traceNorm (ρ z) ≤ ∑ z, w z * 1 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hρ z) (hw z)
      _ ≤ 1 := by simpa using hw1
  have h2 : traceNorm (ρ y - ∑ z, (w z : ℂ) • ρ z) ≤ 2 := by
    have := traceNorm_sub_le (ρ y) 0 (∑ z, (w z : ℂ) • ρ z)
    rw [sub_zero, zero_sub, traceNorm_neg] at this
    linarith [hρ y]
  have h0 := traceNorm_nonneg (ρ y - ∑ z, (w z : ℂ) • ρ z)
  nlinarith

/-- Normalised weights are nonnegative. -/
theorem normW_nonneg {Z : Type*} [Fintype Z] {u : Z → ℝ} (hu : ∀ z, 0 ≤ u z) (z : Z) :
    0 ≤ normW u z :=
  div_nonneg (hu z) (Finset.sum_nonneg fun z _ => hu z)

/-- Normalised weights sum to at most `1`. -/
theorem sum_normW_le {Z : Type*} [Fintype Z] (u : Z → ℝ) : ∑ z, normW u z ≤ 1 := by
  simp only [normW, ← Finset.sum_div]
  exact div_self_le_one _

/-- Normalised weights sum to `1` when the total is nonzero. -/
theorem sum_normW {Z : Type*} [Fintype Z] {u : Z → ℝ} (h : ∑ z, u z ≠ 0) :
    ∑ z, normW u z = 1 := by
  simp only [normW, ← Finset.sum_div]
  exact div_self h

/-- `(c ∑ u) · normW u y = c u y` for nonnegative `u`. -/
theorem mul_normW {Z : Type*} [Fintype Z] {u : Z → ℝ} (hu : ∀ z, 0 ≤ u z) (c : ℝ) (y : Z) :
    c * (∑ z, u z) * normW u y = c * u y := by
  by_cases h : ∑ z, u z = 0
  · have : u y = 0 := le_antisymm
      (h ▸ Finset.single_le_sum (fun z _ => hu z) (Finset.mem_univ y)) (hu y)
    simp [h, this]
  · rw [normW]; field_simp

/-- Averaging an operator family over the `η`-noisy copy of `m` gives
`η F(z₀) + (1 − η) F(m)` (`eq:states-operators-3`). -/
theorem avgOp_noisy {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*} [Fintype ι] (α : ℝ)
    (z₀ m : Z) (F : Z → Matrix ι ι ℂ) :
    avgOp (Game.noisy α z₀ m) F = mixOp (Game.eta α) (F z₀) (F m) := by
  simp only [avgOp, Game.noisy, Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
    apply_ite (fun t : ℝ => (t : ℂ)), Complex.ofReal_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mixOp]
  rw [add_comm]

end Generic

section Real

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  {St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB}

/-- `A_ω(a_C) = 𝔼_{X_i ∼ P̂_{X | Ω_i = o}} A_{ω_{-i}, X_i}(a_C)`. -/
theorem opAo_eq {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) :
    opAo G α x₀ C St r o = avgOp (G.pXgivenDM α x₀ o) (opA G α x₀ C St r) := by
  rcases o with m | m
  · exact (avgOp_noisy α x₀ m _).symm
  · rfl

/-- `B_ω(b_C) = 𝔼_{Y_i ∼ P̂_{Y | Ω_i = o}} B_{ω_{-i}, Y_i}(b_C)`. -/
theorem opBo_eq {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) :
    opBo G α x₀ y₀ C St r o = avgOp (G.pYgivenDM α y₀ o) (opB G α x₀ y₀ C St r) := by
  rcases o with m | m
  · rfl
  · exact (avgOp_noisy α y₀ m _).symm

theorem pXgivenDM_nonneg (hα0 : 0 < α) (hα1 : α < 1) (o : X ⊕ Y) (x : X) :
    0 ≤ G.pXgivenDM α x₀ o x := by
  rcases o with m | m
  · exact Skew.noisy_nonneg hα0 hα1 _ _ _
  · exact Skew.condXY_nonneg _ _

theorem pYgivenDM_nonneg (hα0 : 0 < α) (hα1 : α < 1) (o : X ⊕ Y) (y : Y) :
    0 ≤ G.pYgivenDM α y₀ o y := by
  rcases o with m | m
  · exact Skew.condYX_nonneg _ _
  · exact Skew.noisy_nonneg hα0 hα1 _ _ _

theorem opAo_psd (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (o : X ⊕ Y) : (opAo G α x₀ C St r o).PosSemidef := by
  rw [opAo_eq]
  exact avgOp_posSemidef _ (pXgivenDM_nonneg hα0 hα1 o) _
    fun x => opA_psd_L42 (G := G) x₀ St hα0 hα1 r x

theorem opBo_psd (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (o : X ⊕ Y) : (opBo G α x₀ y₀ C St r o).PosSemidef := by
  rw [opBo_eq]
  exact avgOp_posSemidef _ (pYgivenDM_nonneg hα0 hα1 o) _
    fun y => opB_psd_L42 (G := G) x₀ y₀ St hα0 hα1 r y

/-- `ξ^{E_A}_{r,o,y}` is the reduced state of `Φ̃ = γ⁻¹ (√A_ω ⊗ √B_{ω_{-i},y}) ψ`. -/
theorem xiEA_eq (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y)
    (y : Y) : xiEA G α x₀ y₀ C St r o y = traceB (pureState
      (phiTilde (opAo G α x₀ C St r o) (opB G α x₀ y₀ C St r y) St.ψ)) :=
  condRedA_eq (opAo_psd hα0 hα1 r o) (qY_nonneg i.1 _ hα0 hα1 y)
    (fun _ => margOp_posSemidef _ _ ((St.bob _).posSemidef) _) St.ψ

/-- `λ^{E_B}_{r,o,x}` is the reduced state of `Φ̃ = γ⁻¹ (√A_{ω_{-i},x} ⊗ √B_ω) ψ`. -/
theorem lamEB_eq (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y)
    (x : X) : lamEB G α x₀ y₀ C St r o x = traceA (pureState
      (phiTilde (opA G α x₀ C St r x) (opBo G α x₀ y₀ C St r o) St.ψ)) :=
  condRedB_eq (opBo_psd hα0 hα1 r o) (pX_nonneg i.1 _ hα0 hα1 x)
    (fun _ => margOp_posSemidef _ _ ((St.alice _).posSemidef) _) St.ψ

variable (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

/-- `P_{Ω_i X_i Y_i R_{-i} | W_C}((o,(x,y)),r) = P̂(o) c_r P̂(x|o) P̂(y|o) ⟨ψ|A_x ⊗ B_y|ψ⟩`. -/
theorem lawOQR_link (i : COut C) (o : X ⊕ Y) (x : X) (y : Y) (r : RR C X Y A B i) :
    (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      G.pDM α x₀ y₀ o * L43.l43cL C hG hα0 hα1 St r * (G.pXgivenDM α x₀ o x *
        G.pYgivenDM α y₀ o y * expect St.ψ (opA G α x₀ C St r x ⊗ₖ opB G α x₀ y₀ C St r y)) := by
  rw [Skew.SkewSetup.lawOQR_eq, L43.l43_link C hG hα0 hα1 St i (x, y) r, gam,
    gammaN_sq (opA_psd_L42 (G := G) x₀ St hα0 hα1 r x)
      (opB_psd_L42 (G := G) x₀ y₀ St hα0 hα1 r y)]
  change G.pHat α x₀ y₀ o x y * _ = _
  rw [Game.pHat_eq]
  ring

/-- Summing out `X_i`: `P_{Ω_i Y_i R_{-i} | W_C} = P̂(o) c_r P̂(y|o) ⟨ψ|A_ω ⊗ B_y|ψ⟩`. -/
theorem sum_x_lawOQR (i : COut C) (o : X ⊕ Y) (y : Y) (r : RR C X Y A B i) :
    ∑ x, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      G.pDM α x₀ y₀ o * L43.l43cL C hG hα0 hα1 St r * (G.pYgivenDM α y₀ o y *
        expect St.ψ (opAo G α x₀ C St r o ⊗ₖ opB G α x₀ y₀ C St r y)) := by
  simp only [lawOQR_link hG hα0 hα1, opAo_eq, expect_avgOp_kron, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Summing out `Y_i`: `P_{Ω_i X_i R_{-i} | W_C} = P̂(o) c_r P̂(x|o) ⟨ψ|A_x ⊗ B_ω|ψ⟩`. -/
theorem sum_y_lawOQR (i : COut C) (o : X ⊕ Y) (x : X) (r : RR C X Y A B i) :
    ∑ y, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      G.pDM α x₀ y₀ o * L43.l43cL C hG hα0 hα1 St r * (G.pXgivenDM α x₀ o x *
        expect St.ψ (opA G α x₀ C St r x ⊗ₖ opBo G α x₀ y₀ C St r o)) := by
  simp only [lawOQR_link hG hα0 hα1, opBo_eq, expect_kron_avgOp, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `P_{Ω_i Y_i R_{-i} | W_C}(o, y, r) = P_{Ω_i R_{-i} | W_C}(o, r) · P_{Y_i | R, W_C}(y)`. -/
theorem sum_x_lawOQR_eq_wY (i : COut C) (o : X ⊕ Y) (y : Y) (r : RR C X Y A B i) :
    ∑ x, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      lawOR G α x₀ y₀ C hG hα0 hα1 St i o r * wYi G α x₀ y₀ C St r o y := by
  have hl : lawOR G α x₀ y₀ C hG hα0 hα1 St i o r =
      G.pDM α x₀ y₀ o * L43.l43cL C hG hα0 hα1 St r * ∑ y', (G.pYgivenDM α y₀ o y' *
        expect St.ψ (opAo G α x₀ C St r o ⊗ₖ opB G α x₀ y₀ C St r y')) := by
    rw [lawOR, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [sum_x_lawOQR hG hα0 hα1, Finset.mul_sum]
  rw [hl, wYi, mul_normW, sum_x_lawOQR hG hα0 hα1]
  exact fun y' => mul_nonneg (pYgivenDM_nonneg hα0 hα1 o y')
    (expect_kron_nonneg (opAo_psd hα0 hα1 r o) (opB_psd_L42 (G := G) x₀ y₀ St hα0 hα1 r y') _)

/-- `P_{Ω_i X_i R_{-i} | W_C}(o, x, r) = P_{Ω_i R_{-i} | W_C}(o, r) · P_{X_i | R, W_C}(x)`. -/
theorem sum_y_lawOQR_eq_wX (i : COut C) (o : X ⊕ Y) (x : X) (r : RR C X Y A B i) :
    ∑ y, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      lawOR G α x₀ y₀ C hG hα0 hα1 St i o r * wXi G α x₀ y₀ C St r o x := by
  have hl : lawOR G α x₀ y₀ C hG hα0 hα1 St i o r =
      G.pDM α x₀ y₀ o * L43.l43cL C hG hα0 hα1 St r * ∑ x', (G.pXgivenDM α x₀ o x' *
        expect St.ψ (opA G α x₀ C St r x' ⊗ₖ opBo G α x₀ y₀ C St r o)) := by
    rw [lawOR, Fintype.sum_prod_type]
    simp only [sum_y_lawOQR hG hα0 hα1, Finset.mul_sum]
  rw [hl, wXi, mul_normW, sum_y_lawOQR hG hα0 hα1]
  exact fun x' => mul_nonneg (pXgivenDM_nonneg hα0 hα1 o x')
    (expect_kron_nonneg (opA_psd_L42 (G := G) x₀ St hα0 hα1 r x') (opBo_psd hα0 hα1 r o) _)

end Real

end MIPStar.BVY4.L42.XiY
