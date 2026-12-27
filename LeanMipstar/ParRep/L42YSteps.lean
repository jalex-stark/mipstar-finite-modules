import LeanMipstar.ParRep.L42YLink

/-!
# The per-coordinate steps of BVY `claim:xi-change-y` (lines 1166–1262)

For a fixed coordinate `i ∉ C`, write `d^Y_{r,o,y} = ‖ξ_{r,o,y} − ξ_{r,o}‖₁²`, with
`ξ_{r,o} = ∑_y P_{Y_i|R,W_C}(y) ξ_{r,o,y}` the `E_A` marginal of `ξ_r^{Y_i E_A}`.

* `XiY.gY_le_mi`: Pinsker (line 1180), `𝔼_{R|W_C} 𝔼_{Y_i|R} d^Y / (2 ln 2) ≤ 𝔼_{R|W_C} I(Y_i;E_A)`.
* `XiY.measure_change`: replacing `P_{Ω_i Q_i R_{-i}|W_C}` by `P_{Ω_i Q_i} P_{R_{-i}|W_C}`
  (line 1188) costs `8 ×` the total variation of `lem:classical_skew`.
* `XiY.hY_le`: under `P_{Ω_i Q_i} P_{R_{-i}|W_C}`, the event `Ω_i = (A, x)` with `Y_i = y` has
  weight at least `μ(x, y)/4` (lines 1195–1200).
* `XiY.target_le`: the triangle inequality through `ξ_{r,x}` and the anchor
  `μ(x, ⊥) = α μ_X(x)` (lines 1240–1262).

The mirror statements for `λ` carry the suffix `X`.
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

section Weights

/-- `μ_X(x) ≤ 2 P̂_{M|D=A}(x)`. -/
theorem μX_le_pMA (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (m : X) :
    G.μX m ≤ 2 * G.pMA α x₀ m := by
  have he : 0 < 1 - Game.eta α := by rw [Game.eta]; linarith
  have he1 : 1 - Game.eta α ≤ 1 := by rw [Game.eta]; linarith
  unfold Game.pMA
  split_ifs with h
  · subst h
    rw [hG.μX_anchor, mul_div_assoc', le_div_iff₀ he, Game.eta]
    nlinarith
  · have h0 : 0 ≤ G.μX m := Finset.sum_nonneg fun y _ => G.μ_nonneg m y
    rw [mul_div_assoc', le_div_iff₀ he]
    nlinarith

/-- `μ_Y(y) ≤ 2 P̂_{M|D=B}(y)`. -/
theorem μY_le_pMB (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (m : Y) :
    G.μY m ≤ 2 * G.pMB α y₀ m := by
  have he : 0 < 1 - Game.eta α := by rw [Game.eta]; linarith
  have he1 : 1 - Game.eta α ≤ 1 := by rw [Game.eta]; linarith
  unfold Game.pMB
  split_ifs with h
  · subst h
    rw [hG.μY_anchor, mul_div_assoc', le_div_iff₀ he, Game.eta]
    nlinarith
  · have h0 : 0 ≤ G.μY m := Finset.sum_nonneg fun x _ => G.μ_nonneg x m
    rw [mul_div_assoc', le_div_iff₀ he]
    nlinarith

/-- `μ(m, y) ≤ 4 P̂(Ω_i = (A, m), Y_i = y)`. -/
theorem μ_le_pDM_inl (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (m : X)
    (y : Y) : G.μ m y ≤ 4 * (G.pDM α x₀ y₀ (.inl m) * G.condYX m y) := by
  rw [← G.mul_condYX m y, Game.pDM]
  have := μX_le_pMA hG hα0 hα1 m
  have := Skew.condYX_nonneg (G := G) m y
  nlinarith

/-- `μ(x, m) ≤ 4 P̂(Ω_i = (B, m), X_i = x)`. -/
theorem μ_le_pDM_inr (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (x : X)
    (m : Y) : G.μ x m ≤ 4 * (G.pDM α x₀ y₀ (.inr m) * G.condXY m x) := by
  rw [← G.mul_condXY x m, Game.pDM]
  have := μY_le_pMB hG hα0 hα1 m
  have := Skew.condXY_nonneg (G := G) m x
  nlinarith

end Weights

/-- `d^Y_{r,o,y} = ‖ξ^{E_A}_{r,o,y} − ∑_{y'} P_{Y_i|R}(y') ξ^{E_A}_{r,o,y'}‖₁²`. -/
noncomputable def dY (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) (C : Finset (Fin n))
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB) {i : COut C}
    (r : RR C X Y A B i) (o : X ⊕ Y) (y : Y) : ℝ :=
  traceNorm (xiEA G α x₀ y₀ C St r o y -
    ∑ z, (wYi G α x₀ y₀ C St r o z : ℂ) • xiEA G α x₀ y₀ C St r o z) ^ 2

/-- `d^X_{r,o,x} = ‖λ^{E_B}_{r,o,x} − ∑_{x'} P_{X_i|R}(x') λ^{E_B}_{r,o,x'}‖₁²`. -/
noncomputable def dX (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) (C : Finset (Fin n))
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB) {i : COut C}
    (r : RR C X Y A B i) (o : X ⊕ Y) (x : X) : ℝ :=
  traceNorm (lamEB G α x₀ y₀ C St r o x -
    ∑ z, (wXi G α x₀ y₀ C St r o z : ℂ) • lamEB G α x₀ y₀ C St r o z) ^ 2

section Bounds

variable (hα0 : 0 < α) (hα1 : α < 1)
include hα0 hα1

theorem wYi_nonneg {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) (y : Y) :
    0 ≤ wYi G α x₀ y₀ C St r o y :=
  normW_nonneg (fun y' => mul_nonneg (pYgivenDM_nonneg hα0 hα1 o y')
    (expect_kron_nonneg (opAo_psd hα0 hα1 r o) (opB_psd_L42 (G := G) x₀ y₀ St hα0 hα1 r y') _))
    y

theorem wXi_nonneg {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) (x : X) :
    0 ≤ wXi G α x₀ y₀ C St r o x :=
  normW_nonneg (fun x' => mul_nonneg (pXgivenDM_nonneg hα0 hα1 o x')
    (expect_kron_nonneg (opA_psd_L42 (G := G) x₀ St hα0 hα1 r x') (opBo_psd hα0 hα1 r o) _)) x

theorem dY_le {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) (y : Y) :
    dY G α x₀ y₀ C St r o y ≤ 4 :=
  tn_sub_wsum_sq_le _ (wYi_nonneg hα0 hα1 r o) (sum_normW_le _) _
    (fun z => by rw [xiEA_eq hα0 hα1]; exact tn_traceB_phiTilde_le _ _ _) y

theorem dX_le {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) (x : X) :
    dX G α x₀ y₀ C St r o x ≤ 4 :=
  tn_sub_wsum_sq_le _ (wXi_nonneg hα0 hα1 r o) (sum_normW_le _) _
    (fun z => by rw [lamEB_eq hα0 hα1]; exact tn_traceA_phiTilde_le _ _ _) x

theorem dY_nonneg {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) (y : Y) :
    0 ≤ dY G α x₀ y₀ C St r o y := sq_nonneg _

theorem dX_nonneg {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) (x : X) :
    0 ≤ dX G α x₀ y₀ C St r o x := sq_nonneg _

end Bounds

end MIPStar.BVY4.L42.XiY
