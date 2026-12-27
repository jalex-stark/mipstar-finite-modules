import LeanMipstar.ParRep.L42YPin

/-!
# The per-coordinate target bound of BVY `claim:xi-change-y` (lines 1188–1262)

* `hY_le` (lines 1195–1200):
  `𝔼_{R_{-i}|W_C} 𝔼_μ d^Y_{r,(A,x),y} ≤ 4 𝔼_{P_{Ω_i Q_i} P_{R_{-i}|W_C}} d^Y`.
* `targetY_le`: `𝔼_{R_{-i}|W_C} 𝔼_μ ‖ξ_{r,x,y} − ξ_{r,x,⊥}‖₁² ≤ (16/α)(gY i + 8 tvI i)`.

The `λ` mirrors carry the suffix `X`.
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
  (hW : 0 < probWC C G α x₀ y₀ St.corr)
include hW

/-- The left side of `eq:E_A_1` at coordinate `i`. -/
noncomputable def tY (i : COut C) : ℝ :=
  ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
    traceNorm (xiEA G α x₀ y₀ C St r (.inl x) y - xiEA G α x₀ y₀ C St r (.inl x) y₀) ^ 2

/-- The left side of `eq:E_A_2` at coordinate `i`. -/
noncomputable def tX (i : COut C) : ℝ :=
  ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
    traceNorm (lamEB G α x₀ y₀ C St r (.inr y) x - lamEB G α x₀ y₀ C St r (.inr y) x₀) ^ 2

/-- BVY lines 1195–1200 for `ξ`. -/
theorem hY_le (i : COut C) :
    ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r *
        ∑ x, ∑ y, G.μ x y * dY G α x₀ y₀ C St r (.inl x) y ≤
      4 * ∑ p : ((X ⊕ Y) × (X × Y)) × RR C X Y A B i,
        (realSetup C hG hα0 hα1 St.corr_isProb).ν p.1.1 p.1.2 *
        lawR G α x₀ y₀ C hG hα0 hα1 St i p.2 * dY G α x₀ y₀ C St p.2 p.1.1 p.1.2.2 := by
  conv_rhs => rw [Fintype.sum_prod_type_right]
  rw [Finset.mul_sum Finset.univ _ (4 : ℝ)]
  refine Finset.sum_le_sum fun r _ => ?_
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hL := lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i r
  set L := lawR G α x₀ y₀ C hG hα0 hα1 St i r
  have h2 : 0 ≤ ∑ m : Y, ∑ q : X × Y, (realSetup C hG hα0 hα1 St.corr_isProb).ν (.inr m) q *
      L * dY G α x₀ y₀ C St r (.inr m) q.2 :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (mul_nonneg ((realSetup C hG hα0 hα1 St.corr_isProb).ν_nonneg _ _) hL)
        (dY_nonneg hα0 hα1 r _ _)
  have key : ∀ m : X, ∑ q : X × Y, (realSetup C hG hα0 hα1 St.corr_isProb).ν (.inl m) q *
      L * dY G α x₀ y₀ C St r (.inl m) q.2 =
        ∑ y, G.pDM α x₀ y₀ (.inl m) * G.condYX m y * L * dY G α x₀ y₀ C St r (.inl m) y := by
    intro m
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_x_ν_inl hG hα0 hα1]
  simp only [key]
  have h1 : L * ∑ x, ∑ y, G.μ x y * dY G α x₀ y₀ C St r (.inl x) y ≤
      4 * ∑ m : X, ∑ y, G.pDM α x₀ y₀ (.inl m) * G.condYX m y * L *
        dY G α x₀ y₀ C St r (.inl m) y := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := μ_le_pDM_inl hG hα0 hα1 m y
    have hd := dY_nonneg (G := G) (x₀ := x₀) (y₀ := y₀) (C := C) (St := St) hα0 hα1 r (.inl m) y
    have hLd := mul_nonneg hL hd
    nlinarith
  nlinarith

/-- BVY lines 1195–1200 for `λ`. -/
theorem hX_le (i : COut C) :
    ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r *
        ∑ x, ∑ y, G.μ x y * dX G α x₀ y₀ C St r (.inr y) x ≤
      4 * ∑ p : ((X ⊕ Y) × (X × Y)) × RR C X Y A B i,
        (realSetup C hG hα0 hα1 St.corr_isProb).ν p.1.1 p.1.2 *
        lawR G α x₀ y₀ C hG hα0 hα1 St i p.2 * dX G α x₀ y₀ C St p.2 p.1.1 p.1.2.1 := by
  conv_rhs => rw [Fintype.sum_prod_type_right]
  rw [Finset.mul_sum Finset.univ _ (4 : ℝ)]
  refine Finset.sum_le_sum fun r _ => ?_
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hL := lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i r
  set L := lawR G α x₀ y₀ C hG hα0 hα1 St i r
  have h2 : 0 ≤ ∑ m : X, ∑ q : X × Y, (realSetup C hG hα0 hα1 St.corr_isProb).ν (.inl m) q *
      L * dX G α x₀ y₀ C St r (.inl m) q.1 :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (mul_nonneg ((realSetup C hG hα0 hα1 St.corr_isProb).ν_nonneg _ _) hL)
        (dX_nonneg hα0 hα1 r _ _)
  have key : ∀ m : Y, ∑ q : X × Y, (realSetup C hG hα0 hα1 St.corr_isProb).ν (.inr m) q *
      L * dX G α x₀ y₀ C St r (.inr m) q.1 =
        ∑ x, G.pDM α x₀ y₀ (.inr m) * G.condXY m x * L * dX G α x₀ y₀ C St r (.inr m) x := by
    intro m
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_y_ν_inr hG hα0 hα1]
  simp only [key]
  have h1 : L * ∑ x, ∑ y, G.μ x y * dX G α x₀ y₀ C St r (.inr y) x ≤
      4 * ∑ m : Y, ∑ x, G.pDM α x₀ y₀ (.inr m) * G.condXY m x * L *
        dX G α x₀ y₀ C St r (.inr m) x := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := μ_le_pDM_inr hG hα0 hα1 x m
    have hd := dX_nonneg (G := G) (x₀ := x₀) (y₀ := y₀) (C := C) (St := St) hα0 hα1 r (.inr m) x
    have hLd := mul_nonneg hL hd
    nlinarith
  nlinarith

/-- BVY lines 1188–1262 at coordinate `i`, for `ξ`. -/
theorem targetY_le (i : COut C) :
    tY hG hα0 hα1 (St := St) i ≤
      16 / α * (gY hG hα0 hα1 (St := St) i + 8 * tvI hG hα0 hα1 (St := St) i) := by
  have hstep : ∀ (r : RR C X Y A B i) (x : X), ∑ y, G.μ x y *
      traceNorm (xiEA G α x₀ y₀ C St r (.inl x) y - xiEA G α x₀ y₀ C St r (.inl x) y₀) ^ 2 ≤
        4 / α * ∑ y, G.μ x y * dY G α x₀ y₀ C St r (.inl x) y := fun r x =>
    anchor_sum hα0 hα1 (G.μ x) _ _ (G.μ_nonneg x) (dY_nonneg hα0 hα1 r _) y₀
      (fun y => tn_sq_tri _ _ _) (hG.μ_right x)
  have h1 : tY hG hα0 hα1 (St := St) i ≤ 4 / α * ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r *
      ∑ x, ∑ y, G.μ x y * dY G α x₀ y₀ C St r (.inl x) y := by
    rw [tY, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hL := lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i r
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (hstep r x) hL
    linarith
  have h2 := hY_le hG hα0 hα1 hW i
  have h3 := measure_change hG hα0 hα1 hW i
    (fun p => dY G α x₀ y₀ C St p.2 p.1.1 p.1.2.2) (fun p => dY_nonneg hα0 hα1 _ _ _)
    (fun p => dY_le hα0 hα1 _ _ _)
  rw [sum_lawOQR_fY hG hα0 hα1 hW] at h3
  have h4 : ∑ p : ((X ⊕ Y) × (X × Y)) × RR C X Y A B i,
        (realSetup C hG hα0 hα1 St.corr_isProb).ν p.1.1 p.1.2 *
      lawR G α x₀ y₀ C hG hα0 hα1 St i p.2 * dY G α x₀ y₀ C St p.2 p.1.1 p.1.2.2 ≤
        gY hG hα0 hα1 (St := St) i + 8 * tvI hG hα0 hα1 (St := St) i := h3
  have ha : 0 ≤ 4 / α := by positivity
  calc tY hG hα0 hα1 (St := St) i ≤ 4 / α * (4 * (gY hG hα0 hα1 (St := St) i +
        8 * tvI hG hα0 hα1 (St := St) i)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) ha)
    _ = _ := by ring

/-- BVY lines 1188–1262 at coordinate `i`, for `λ`. -/
theorem targetX_le (i : COut C) :
    tX hG hα0 hα1 (St := St) i ≤
      16 / α * (gX hG hα0 hα1 (St := St) i + 8 * tvI hG hα0 hα1 (St := St) i) := by
  have hstep : ∀ (r : RR C X Y A B i) (y : Y), ∑ x, G.μ x y *
      traceNorm (lamEB G α x₀ y₀ C St r (.inr y) x - lamEB G α x₀ y₀ C St r (.inr y) x₀) ^ 2 ≤
        4 / α * ∑ x, G.μ x y * dX G α x₀ y₀ C St r (.inr y) x := fun r y =>
    anchor_sum hα0 hα1 (fun x => G.μ x y) _ _ (fun x => G.μ_nonneg x y)
      (dX_nonneg hα0 hα1 r _) x₀ (fun x => tn_sq_tri _ _ _) (hG.μ_left y)
  have h1 : tX hG hα0 hα1 (St := St) i ≤ 4 / α * ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r *
      ∑ x, ∑ y, G.μ x y * dX G α x₀ y₀ C St r (.inr y) x := by
    rw [tX, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hL := lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i r
    rw [Finset.sum_comm (f := fun x y => G.μ x y * traceNorm _ ^ 2),
      Finset.sum_comm (f := fun x y => G.μ x y * dX G α x₀ y₀ C St r (.inr y) x)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (hstep r y) hL
    linarith
  have h2 := hX_le hG hα0 hα1 hW i
  have h3 := measure_change hG hα0 hα1 hW i
    (fun p => dX G α x₀ y₀ C St p.2 p.1.1 p.1.2.1) (fun p => dX_nonneg hα0 hα1 _ _ _)
    (fun p => dX_le hα0 hα1 _ _ _)
  rw [sum_lawOQR_fX hG hα0 hα1 hW] at h3
  have h4 : ∑ p : ((X ⊕ Y) × (X × Y)) × RR C X Y A B i,
        (realSetup C hG hα0 hα1 St.corr_isProb).ν p.1.1 p.1.2 *
      lawR G α x₀ y₀ C hG hα0 hα1 St i p.2 * dX G α x₀ y₀ C St p.2 p.1.1 p.1.2.1 ≤
        gX hG hα0 hα1 (St := St) i + 8 * tvI hG hα0 hα1 (St := St) i := h3
  have ha : 0 ≤ 4 / α := by positivity
  calc tX hG hα0 hα1 (St := St) i ≤ 4 / α * (4 * (gX hG hα0 hα1 (St := St) i +
        8 * tvI hG hα0 hα1 (St := St) i)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) ha)
    _ = _ := by ring

end MIPStar.BVY4.L42.XiY
