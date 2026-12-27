import LeanMipstar.ParRep.Setup
import LeanMipstar.ParRep.Skew

/-!
# `lem:classical_skew` for the measure `P` of an anchored game (BVY, Sections 3.1–3.2)

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), lines 641–809.

`Skew.lean` proves `lem:classical_skew` for any `SkewSetup`. Here we supply the single-copy
part of `P`: the law of `(Ωᵢ, Xᵢ, Yᵢ)` is `P̂` (`Game.pHat`, with `Ωᵢ = (D, M) ∈ X ⊕ Y`), and
the anchor bound `P̂(Xᵢ = ⊥, Yᵢ = ⊥ | Ωᵢ) ≥ η α = α²/2` holds (`pHatν_anchor`), which gives
the constants `6√δ/α²` (item 3) and `13√δ/α²` (item 4).

The part of `P` on the coordinates in `C` and the answers (`P₀`, `K`, `f` of `SkewSetup`) is
left as data: for a strategy with correlation `corr` for `Gⁿ` it is
`P₀ = ∏_{i ∈ C} μ(xᵢ, yᵢ)`, `K = P_{A_C B_C | X Y}` and `f = 𝟙[W_C]`
(`claim:ufacts`, item 2: `(A, B)` depends on `Ω` only through `(X, Y)`).
-/

open Real

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace Skew

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y}

/-- The law `P̂` of `(Ωᵢ, (Xᵢ, Yᵢ))` (BVY lines 545–575) as a function on `Ωᵢ × (Xᵢ, Yᵢ)`. -/
noncomputable def pHatν (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) (o : X ⊕ Y) (q : X × Y) :
    ℝ :=
  G.pHat α x₀ y₀ o q.1 q.2

theorem noisy_nonneg {Z : Type*} [DecidableEq Z] (hα0 : 0 < α) (hα1 : α < 1) (z₀ m z : Z) :
    0 ≤ Game.noisy α z₀ m z := by
  unfold Game.noisy Game.eta
  have h1 : (0 : ℝ) ≤ 1 - α / 2 := by linarith
  have h2 : (0 : ℝ) ≤ α / 2 := by linarith
  split_ifs <;> linarith

theorem condYX_nonneg (x : X) (y : Y) : 0 ≤ G.condYX x y :=
  div_nonneg (G.μ_nonneg x y) (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _)

theorem condXY_nonneg (y : Y) (x : X) : 0 ≤ G.condXY y x :=
  div_nonneg (G.μ_nonneg x y) (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _)

theorem pMA_nonneg (hα0 : 0 < α) (hα1 : α < 1) (m : X) : 0 ≤ G.pMA α x₀ m := by
  unfold Game.pMA Game.eta
  have h1 : (0 : ℝ) < 1 - α / 2 := by linarith
  split_ifs
  · exact div_nonneg (by linarith) h1.le
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _) h1.le

theorem pMB_nonneg (hα0 : 0 < α) (hα1 : α < 1) (m : Y) : 0 ≤ G.pMB α y₀ m := by
  unfold Game.pMB Game.eta
  have h1 : (0 : ℝ) < 1 - α / 2 := by linarith
  split_ifs
  · exact div_nonneg (by linarith) h1.le
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _) h1.le

theorem pHatν_nonneg (hα0 : 0 < α) (hα1 : α < 1) (o : X ⊕ Y) (q : X × Y) :
    0 ≤ pHatν G α x₀ y₀ o q := by
  rcases o with m | m
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pMA_nonneg hα0 hα1 m))
      (noisy_nonneg hα0 hα1 _ _ _)) (condYX_nonneg _ _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pMB_nonneg hα0 hα1 m))
      (condXY_nonneg _ _)) (noisy_nonneg hα0 hα1 _ _ _)

theorem sum_pHatν (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ o, ∑ q, pHatν G α x₀ y₀ o q = 1 := by
  rw [Finset.sum_comm]
  simp only [pHatν, Fintype.sum_prod_type]
  rw [← G.sum_μ hG.total_ne]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    hG.pHat_marginal hα0 hα1 x y

/-- The anchor bound used in the proof of items 3 and 4 (BVY lines 780–790):
`P̂(Xᵢ = ⊥, Yᵢ = ⊥ | Ωᵢ = ω) ≥ η α = α²/2`, in the division-free form
`(α²/2) P̂(Ωᵢ = ω) ≤ P̂(Ωᵢ = ω, Xᵢ = ⊥, Yᵢ = ⊥)`. -/
theorem pHatν_anchor (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (o : X ⊕ Y) :
    α ^ 2 / 2 * ∑ q, pHatν G α x₀ y₀ o q ≤ pHatν G α x₀ y₀ o (x₀, y₀) := by
  have hη : Game.eta α = α / 2 := rfl
  rcases o with m | m
  · simp only [pHatν, Game.pHat, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    have hn : α / 2 ≤ Game.noisy α x₀ m x₀ := by
      unfold Game.noisy; rw [hη, if_pos rfl]
      have : (0 : ℝ) ≤ if x₀ = m then 1 - α / 2 else 0 := by split_ifs <;> linarith
      linarith
    have hs : ∑ y, G.condYX m y = G.μX m / G.μX m := by
      simp only [Game.condYX, ← Finset.sum_div]; rfl
    have hc : G.condYX m y₀ = α * (G.μX m / G.μX m) := by
      rw [Game.condYX, hG.μ_right, Game.μX, mul_div_assoc]
    have hsn : 0 ≤ G.μX m / G.μX m :=
      div_nonneg (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _)
        (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _)
    have hp := pMA_nonneg (G := G) (x₀ := x₀) hα0 hα1 m
    rw [Game.sum_noisy, hs, hc]
    have : 0 ≤ 1 / 2 * G.pMA α x₀ m * (G.μX m / G.μX m) * α := by positivity
    nlinarith
  · simp only [pHatν, Game.pHat, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    have hn : α / 2 ≤ Game.noisy α y₀ m y₀ := by
      unfold Game.noisy; rw [hη, if_pos rfl]
      have : (0 : ℝ) ≤ if y₀ = m then 1 - α / 2 else 0 := by split_ifs <;> linarith
      linarith
    have hs : ∑ x, G.condXY m x = G.μY m / G.μY m := by
      simp only [Game.condXY, ← Finset.sum_div]; rfl
    have hc : G.condXY m x₀ = α * (G.μY m / G.μY m) := by
      rw [Game.condXY, hG.μ_left, Game.μY, mul_div_assoc]
    have hsn : 0 ≤ G.μY m / G.μY m :=
      div_nonneg (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _)
        (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _)
    have hp := pMB_nonneg (G := G) (y₀ := y₀) hα0 hα1 m
    rw [Game.sum_noisy, hs, hc]
    have : 0 ≤ 1 / 2 * G.pMB α y₀ m * (G.μY m / G.μY m) * α := by positivity
    nlinarith

/-- The `SkewSetup` of `P` for an anchored game: `(Ωᵢ, Xᵢ, Yᵢ) ∼ P̂` i.i.d. for `i ∉ C`,
`q_⊥ = (⊥, ⊥)`, `c = η α = α²/2`; `P₀`, `K`, `f` describe the coordinates in `C` and the
answers (see the module docstring). -/
noncomputable def ofGame {ι T0 V : Type*} [Fintype ι] [Fintype T0] [Fintype V]
    (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (P0 : T0 → ℝ) (K : T0 → (ι → X × Y) → V → ℝ) (f : T0 → V → ℝ)
    (hP0 : ∀ t, 0 ≤ P0 t) (hP1 : ∑ t, P0 t = 1) (hK0 : ∀ t q v, 0 ≤ K t q v)
    (hK1 : ∀ t q, ∑ v, K t q v = 1) (hf0 : ∀ t v, 0 ≤ f t v) (hf1 : ∀ t v, f t v ≤ 1) :
    SkewSetup ι (X ⊕ Y) (X × Y) T0 V where
  ν := pHatν G α x₀ y₀
  P0 := P0
  K := K
  f := f
  qbot := (x₀, y₀)
  c := α ^ 2 / 2
  ν_nonneg := pHatν_nonneg hα0 hα1
  sum_ν := sum_pHatν hG hα0 hα1
  P0_nonneg := hP0
  sum_P0 := hP1
  K_nonneg := hK0
  sum_K := hK1
  f_nonneg := hf0
  f_le_one := hf1
  c_pos := by positivity
  c_le_one := by nlinarith
  ν_qbot := pHatν_anchor hG hα0 hα1

section Constants

variable {ι T0 V : Type*} [Fintype ι] [Fintype T0] [Fintype V] [DecidableEq ι] [DecidableEq T0]
  [DecidableEq V]

/-- BVY `lem:classical_skew`, item 3 (line 694) for an anchored game, `K = 6`:
`𝔼ᵢ ‖P_{Ωᵢ|W} P_{R_{-i}|XᵢYᵢ=(⊥,⊥),W} - P_{ΩᵢR_{-i}|W}‖ ≤ 6√δ / α²`. -/
theorem classical_skew_3_anchored [Nonempty ι] (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α)
    (hα1 : α < 1) (P0 : T0 → ℝ) (K : T0 → (ι → X × Y) → V → ℝ) (f : T0 → V → ℝ)
    (hP0 : ∀ t, 0 ≤ P0 t) (hP1 : ∑ t, P0 t = 1) (hK0 : ∀ t q v, 0 ≤ K t q v)
    (hK1 : ∀ t q, ∑ v, K t q v = 1) (hf0 : ∀ t v, 0 ≤ f t v) (hf1 : ∀ t v, f t v ≤ 1)
    (hW : 0 < (ofGame hG hα0 hα1 P0 K f hP0 hP1 hK0 hK1 hf0 hf1).pW) :
    let S := ofGame hG hα0 hα1 P0 K f hP0 hP1 hK0 hK1 hf0 hf1
    (1 / Fintype.card ι) * ∑ i, tvDist (jointOf (S.lawO i) fun _ => S.condRQ i (x₀, y₀))
      (jointOf (S.lawO i) (S.condRO i)) ≤ 6 * √S.δ / α ^ 2 := by
  intro S
  have h := SkewSetup.classical_skew_3 hW
  have he : 3 * √S.δ / S.c = 6 * √S.δ / α ^ 2 := by
    change 3 * √S.δ / (α ^ 2 / 2) = _
    field_simp; ring
  rw [he] at h
  exact h

/-- BVY `lem:classical_skew`, item 4 (line 695) for an anchored game, `K = 13`:
`𝔼ᵢ ‖P_{XᵢYᵢ} P_{R_{-i}|XᵢYᵢ=(⊥,⊥),W} - P_{XᵢYᵢ} P_{R_{-i}|XᵢYᵢ,W}‖ ≤ 13√δ / α²`. -/
theorem classical_skew_4_anchored [Nonempty ι] (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α)
    (hα1 : α < 1) (P0 : T0 → ℝ) (K : T0 → (ι → X × Y) → V → ℝ) (f : T0 → V → ℝ)
    (hP0 : ∀ t, 0 ≤ P0 t) (hP1 : ∑ t, P0 t = 1) (hK0 : ∀ t q v, 0 ≤ K t q v)
    (hK1 : ∀ t q, ∑ v, K t q v = 1) (hf0 : ∀ t v, 0 ≤ f t v) (hf1 : ∀ t v, f t v ≤ 1)
    (hW : 0 < (ofGame hG hα0 hα1 P0 K f hP0 hP1 hK0 hK1 hf0 hf1).pW) :
    let S := ofGame hG hα0 hα1 P0 K f hP0 hP1 hK0 hK1 hf0 hf1
    (1 / Fintype.card ι) * ∑ i, tvDist (jointOf S.νQ fun _ => S.condRQ i (x₀, y₀))
      (jointOf S.νQ (S.condRQ i)) ≤ 13 * √S.δ / α ^ 2 := by
  intro S
  have h := SkewSetup.classical_skew_4 hW
  have hs : 0 ≤ √S.δ := Real.sqrt_nonneg _
  have hα2 : 0 < α ^ 2 := by positivity
  have he : (3 / S.c + 7) * √S.δ = (6 + 7 * α ^ 2) * √S.δ / α ^ 2 := by
    change (3 / (α ^ 2 / 2) + 7) * √S.δ = _
    field_simp; ring
  have hle : (6 + 7 * α ^ 2) * √S.δ / α ^ 2 ≤ 13 * √S.δ / α ^ 2 := by
    apply div_le_div_of_nonneg_right _ hα2.le
    have : α ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [he] at h
  exact h.trans hle

end Constants

end Skew

end MIPStar
