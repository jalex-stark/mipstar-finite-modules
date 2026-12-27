import LeanMipstar.ParRep.L42YSteps

/-!
# Per-coordinate inequalities of BVY `claim:xi-change-y` (lines 1166–1262)

Fix `i ∉ C`. With `S` the real `SkewSetup`, write `P = P_{Ω_i Q_i R_{-i} | W_C}` (`lawOQR`) and
`P* = P_{Ω_i Q_i} · P_{R_{-i} | W_C}` (`ν · lawR`).

* `gY i = 𝔼_{R|W_C} 𝔼_{Y_i|R} d^Y` equals `𝔼_P d^Y` (`sum_lawOQR_fY`), is at most `4`, and
  is at most `2 ln 2 · 𝔼_{R|W_C} I(Y_i;E_A)` (`pinsker_or`, BVY line 1180).
* `measure_change`: `𝔼_{P*} f ≤ 𝔼_P f + 8 · tvI i` for `0 ≤ f ≤ 4` (line 1188).
* `hY_le`: `𝔼_{R_{-i}|W_C} 𝔼_μ d^Y_{r,(A,x),y} ≤ 4 𝔼_{P*} d^Y` (lines 1195–1200).
* `anchor_sum`: the step through `y = ⊥` (lines 1240–1262).

The `λ` mirrors carry the suffix `X`.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42.XiY

open SkewReal BVYStates GammaReal QInfo

/-- `‖a − b‖₁² ≤ 2‖a − c‖₁² + 2‖b − c‖₁²`. -/
theorem tn_sq_tri {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : Matrix ι ι ℂ) :
    traceNorm (a - b) ^ 2 ≤ 2 * traceNorm (a - c) ^ 2 + 2 * traceNorm (b - c) ^ 2 := by
  have h := traceNorm_sub_le a c b
  rw [traceNorm_sub_comm c b] at h
  have h0 := traceNorm_nonneg (a - b)
  nlinarith [sq_nonneg (traceNorm (a - c) - traceNorm (b - c))]

/-- The anchor step (BVY lines 1240–1262): if `t_z ≤ 2 d_z + 2 d_{z₀}` and
`w(z₀) = α ∑ w`, then `∑ w t ≤ (4/α) ∑ w d`. -/
theorem anchor_sum {Z : Type*} [Fintype Z] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w t d : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hd : ∀ z, 0 ≤ d z) (z₀ : Z) (ht : ∀ z, t z ≤ 2 * d z + 2 * d z₀)
    (hz : w z₀ = α * ∑ z, w z) : ∑ z, w z * t z ≤ 4 / α * ∑ z, w z * d z := by
  have h1 : ∑ z, w z * t z ≤ 2 * ∑ z, w z * d z + 2 * ((∑ z, w z) * d z₀) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => by nlinarith [ht z, hw z]
  have h2 : w z₀ * d z₀ ≤ ∑ z, w z * d z :=
    Finset.single_le_sum (f := fun z => w z * d z) (fun z _ => mul_nonneg (hw z) (hd z))
      (Finset.mem_univ z₀)
  rw [hz] at h2
  have hD : 0 ≤ ∑ z, w z * d z := Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (hd z)
  rw [div_mul_eq_mul_div, le_div_iff₀ hα0]
  nlinarith

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  {St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB}
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

/-- The total variation terms of `lem:classical_skew` (items 2, 3, 1) at coordinate `i`. -/
noncomputable def tvI (i : COut C) : ℝ :=
  tvDist ((realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i)
      ((realSetup C hG hα0 hα1 St.corr_isProb).lawB i) +
    2 * tvDist (jointOf ((realSetup C hG hα0 hα1 St.corr_isProb).lawO i)
        fun _ => (realSetup C hG hα0 hα1 St.corr_isProb).condRQ i (x₀, y₀))
      (jointOf ((realSetup C hG hα0 hα1 St.corr_isProb).lawO i)
        ((realSetup C hG hα0 hα1 St.corr_isProb).condRO i)) +
    tvDist ((realSetup C hG hα0 hα1 St.corr_isProb).lawOQ i)
      (realSetup C hG hα0 hα1 St.corr_isProb).νOQ

/-- BVY line 1188: changing `P_{Ω_i Q_i R_{-i}|W_C}` to `P_{Ω_i Q_i} P_{R_{-i}|W_C}` in the
expectation of `0 ≤ f ≤ 4` costs at most `8 · tvI`. -/
theorem measure_change (hW : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C)
    (f : ((X ⊕ Y) × (X × Y)) × RR C X Y A B i → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (hf4 : ∀ p, f p ≤ 4) :
    ∑ p, (realSetup C hG hα0 hα1 St.corr_isProb).ν p.1.1 p.1.2 *
        lawR G α x₀ y₀ C hG hα0 hα1 St i p.2 * f p ≤
      ∑ p, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i p * f p +
        8 * tvI hG hα0 hα1 (St := St) i := by
  have hW' : 0 < (realSetup C hG hα0 hα1 St.corr_isProb).pW := by
    rwa [pW_eq_probWC C hG hα0 hα1 St.corr_isProb]
  have h := Skew.sum_mul_le_add_tvDist
    (fun p : ((X ⊕ Y) × (X × Y)) × RR C X Y A B i =>
      (realSetup C hG hα0 hα1 St.corr_isProb).ν p.1.1 p.1.2 *
        ∑ o, (realSetup C hG hα0 hα1 St.corr_isProb).hol.QTV (Skew.SkewSetup.ins i o p.2))
    ((realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i) f hf0 hf4
  have ht := tv_chain hW' i
  have hq : (realSetup C hG hα0 hα1 St.corr_isProb).qbot = (x₀, y₀) := rfl
  rw [hq] at ht
  rw [tvDist_comm] at h
  beta_reduce at h
  simp only [lawR_eq]
  unfold tvI
  linarith

/-- `∑_x P̂(Ω_i = (A, m), x, y) = P̂(A, m) μ_{Y|X}(y|m)`. -/
theorem sum_x_ν_inl (m : X) (y : Y) :
    ∑ x, (realSetup C hG hα0 hα1 St.corr_isProb).ν (.inl m) (x, y) =
      G.pDM α x₀ y₀ (.inl m) * G.condYX m y := by
  change ∑ x, G.pHat α x₀ y₀ (.inl m) x y = _
  simp only [Game.pHat_eq, Game.pXgivenDM, Game.pYgivenDM]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Game.sum_noisy, mul_one]

/-- `∑_y P̂(Ω_i = (B, m), x, y) = P̂(B, m) μ_{X|Y}(x|m)`. -/
theorem sum_y_ν_inr (m : Y) (x : X) :
    ∑ y, (realSetup C hG hα0 hα1 St.corr_isProb).ν (.inr m) (x, y) =
      G.pDM α x₀ y₀ (.inr m) * G.condXY m x := by
  change ∑ y, G.pHat α x₀ y₀ (.inr m) x y = _
  simp only [Game.pHat_eq, Game.pXgivenDM, Game.pYgivenDM]
  rw [← Finset.mul_sum, Game.sum_noisy, mul_one]

end MIPStar.BVY4.L42.XiY
