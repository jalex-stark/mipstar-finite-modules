import LeanMipstar.ParRep.Anchor
import LeanMipstar.ParRep.Prob

/-!
# The dependency-breaking measure `P` (BVY, Section 3.1)

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), Section 3.1, lines 545–641.

Fix a game `G` that is `α`-anchored at `(x₀, y₀)` (`Game.IsAnchored`) with `0 < α < 1`.

* `pHat`: the single-copy law `P̂` of `(D, M, X, Y)`. The pair `(D, M)` is encoded as
  `ω : X ⊕ Y`: `Sum.inl m` means `D = A, M = m`, `Sum.inr m` means `D = B, M = m`.
* `pHat_condIndep`: `clm:dependency-breaking-1` (line 577).
* `pHat_sum_inl`, `pHat_sum_inr`, `pHat_marginal`: `clm:dependency-breaking-2` (line 588).
* `bigP`: the measure `P` on `(D, M, X, Y, A, B)` for `n` copies and a strategy, and
  `bigP_marginal`: `claim:abxy` (line 626).

Modelling: `μ_{Y|X}(y | x) = μ(x, y) / μ_X(x)` with Lean's convention `t / 0 = 0`; only the
products `μ_X(x) μ_{Y|X}(y|x) = μ(x, y)` matter (`mul_condYX`), and on the anchor
`μ_X(x₀) = α > 0`.
-/

open scoped Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace Game

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y]
variable (G : Game X Y A B)

/-- The marginal `μ_X`. -/
noncomputable def μX (x : X) : ℝ := ∑ y, G.μ x y

/-- The marginal `μ_Y`. -/
noncomputable def μY (y : Y) : ℝ := ∑ x, G.μ x y

/-- The conditional `μ_{Y|X}(y | x)` (`0` where `μ_X(x) = 0`). -/
noncomputable def condYX (x : X) (y : Y) : ℝ := G.μ x y / G.μX x

/-- The conditional `μ_{X|Y}(x | y)` (`0` where `μ_Y(y) = 0`). -/
noncomputable def condXY (y : Y) (x : X) : ℝ := G.μ x y / G.μY y

theorem mul_condYX (x : X) (y : Y) : G.μX x * G.condYX x y = G.μ x y := by
  by_cases h : G.μX x = 0
  · have : G.μ x y = 0 := by
      have hle : G.μ x y ≤ G.μX x :=
        Finset.single_le_sum (fun y _ => G.μ_nonneg x y) (Finset.mem_univ y)
      linarith [G.μ_nonneg x y]
    rw [this, condYX, this, zero_div, mul_zero]
  · rw [condYX, mul_div_cancel₀ _ h]

theorem mul_condXY (x : X) (y : Y) : G.μY y * G.condXY y x = G.μ x y := by
  by_cases h : G.μY y = 0
  · have : G.μ x y = 0 := by
      have hle : G.μ x y ≤ G.μY y :=
        Finset.single_le_sum (fun x _ => G.μ_nonneg x y) (Finset.mem_univ x)
      linarith [G.μ_nonneg x y]
    rw [this, condXY, this, zero_div, mul_zero]
  · rw [condXY, mul_div_cancel₀ _ h]

variable (α : ℝ) (x₀ : X) (y₀ : Y)

/-- The noise parameter `η = α/2` (BVY, `eq:def-eta`, line 549). -/
noncomputable def eta : ℝ := α / 2

/-- `P̂_{M | D = A}` (BVY, line 552). -/
noncomputable def pMA (m : X) : ℝ :=
  if m = x₀ then (α - eta α) / (1 - eta α) else G.μX m / (1 - eta α)

/-- `P̂_{M | D = B}` (BVY, line 552). -/
noncomputable def pMB (m : Y) : ℝ :=
  if m = y₀ then (α - eta α) / (1 - eta α) else G.μY m / (1 - eta α)

/-- The `η`-noisy copy of `m`: equal to `m` with probability `1 - η` and to the anchor `z₀`
with probability `η` (BVY, line 571). -/
noncomputable def noisy {Z : Type*} [DecidableEq Z] (z₀ m z : Z) : ℝ :=
  (if z = m then 1 - eta α else 0) + (if z = z₀ then eta α else 0)

/-- The single-copy law `P̂(D, M, X, Y)` (BVY, lines 545–575), `D` uniform on `{A, B}`. -/
noncomputable def pHat : X ⊕ Y → X → Y → ℝ
  | .inl m, x, y => 1 / 2 * G.pMA α x₀ m * noisy α x₀ m x * G.condYX m y
  | .inr m, x, y => 1 / 2 * G.pMB α y₀ m * G.condXY m x * noisy α y₀ m y

/-- `P̂_{DM}`. -/
noncomputable def pDM : X ⊕ Y → ℝ
  | .inl m => 1 / 2 * G.pMA α x₀ m
  | .inr m => 1 / 2 * G.pMB α y₀ m

/-- `P̂_{X | DM}`. -/
noncomputable def pXgivenDM : X ⊕ Y → X → ℝ
  | .inl m, x => noisy α x₀ m x
  | .inr m, x => G.condXY m x

/-- `P̂_{Y | DM}`. -/
noncomputable def pYgivenDM : X ⊕ Y → Y → ℝ
  | .inl m, y => G.condYX m y
  | .inr m, y => noisy α y₀ m y

theorem pHat_eq (ω : X ⊕ Y) (x : X) (y : Y) :
    G.pHat α x₀ y₀ ω x y = G.pDM α x₀ y₀ ω * G.pXgivenDM α x₀ ω x * G.pYgivenDM α y₀ ω y := by
  rcases ω with m | m
  · rfl
  · simp only [pHat, pDM, pXgivenDM, pYgivenDM]

theorem sum_noisy {Z : Type*} [Fintype Z] [DecidableEq Z] (z₀ m : Z) :
    ∑ z, noisy α z₀ m z = 1 := by
  simp only [noisy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

section Anchored

variable {G α x₀ y₀}
variable (hG : G.IsAnchored α x₀ y₀)
include hG

theorem IsAnchored.μX_anchor : G.μX x₀ = α := by
  simp only [μX, hG.μ_left, ← Finset.mul_sum]
  rw [Finset.sum_comm, G.sum_μ hG.total_ne, mul_one]

theorem IsAnchored.μY_anchor : G.μY y₀ = α := by
  simp only [μY, hG.μ_right, ← Finset.mul_sum, G.sum_μ hG.total_ne, mul_one]

theorem IsAnchored.condYX_anchor (hα : α ≠ 0) (y : Y) : G.condYX x₀ y = G.μY y := by
  rw [condYX, hG.μX_anchor, hG.μ_left, μY, mul_div_cancel_left₀ _ hα]

theorem IsAnchored.condXY_anchor (hα : α ≠ 0) (x : X) : G.condXY y₀ x = G.μX x := by
  rw [condXY, hG.μY_anchor, hG.μ_right, μX, mul_div_cancel_left₀ _ hα]

/-- The conditional distribution of `Y` given `(D, M)` sums to one (needs `μ_X(m) > 0` for
`D = A`; we state the normalisation of `P̂` overall instead, see `pHat_marginal`). -/
theorem IsAnchored.sum_pHat_inl (hα0 : 0 < α) (hα1 : α < 1) (y : Y) (x : X) :
    ∑ m, G.pHat α x₀ y₀ (.inl m) x y = 1 / 2 * G.μ x y := by
  have hη : 1 - eta α ≠ 0 := by simp only [eta]; linarith
  simp only [pHat]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
  have hrest : ∀ m ∈ Finset.univ.erase x₀, 1 / 2 * G.pMA α x₀ m * noisy α x₀ m x * G.condYX m y
      = (if x = m then 1 / 2 * G.μ m y else 0) + (if x = x₀ then 1 / 2 * eta α / (1 - eta α) *
        G.μ m y else 0) := by
    intro m hm
    have hm' : m ≠ x₀ := Finset.ne_of_mem_erase hm
    simp only [pMA, if_neg hm', noisy]
    rw [← G.mul_condYX m y]
    split_ifs <;> field_simp <;> ring
  rw [Finset.sum_congr rfl hrest, Finset.sum_add_distrib]
  simp only [pMA, if_pos rfl, noisy, hG.condYX_anchor hα0.ne']
  by_cases hx : x = x₀
  · subst hx
    simp only [if_pos rfl, Finset.sum_ite_eq, Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, if_false, Finset.sum_const_zero, zero_add, ite_true, if_true]
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [show ∑ m, G.μ m y = G.μY y from rfl, hG.μ_left]
    simp only [eta]
    simp only [μY]
    have h2 : (2 : ℝ) - α ≠ 0 := by linarith
    field_simp
    ring
  · simp only [if_neg hx, Finset.sum_const_zero, add_zero, mul_zero, zero_add]
    rw [Finset.sum_ite_eq]
    simp [hx]

/-- The symmetric statement for `D = B`. -/
theorem IsAnchored.sum_pHat_inr (hα0 : 0 < α) (hα1 : α < 1) (y : Y) (x : X) :
    ∑ m, G.pHat α x₀ y₀ (.inr m) x y = 1 / 2 * G.μ x y := by
  have hη : 1 - eta α ≠ 0 := by simp only [eta]; linarith
  simp only [pHat]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
  have hrest : ∀ m ∈ Finset.univ.erase y₀, 1 / 2 * G.pMB α y₀ m * G.condXY m x * noisy α y₀ m y
      = (if y = m then 1 / 2 * G.μ x m else 0) + (if y = y₀ then 1 / 2 * eta α / (1 - eta α) *
        G.μ x m else 0) := by
    intro m hm
    have hm' : m ≠ y₀ := Finset.ne_of_mem_erase hm
    simp only [pMB, if_neg hm', noisy]
    rw [← G.mul_condXY x m]
    split_ifs <;> field_simp <;> ring
  rw [Finset.sum_congr rfl hrest, Finset.sum_add_distrib]
  simp only [pMB, if_pos rfl, noisy, hG.condXY_anchor hα0.ne']
  by_cases hy : y = y₀
  · subst hy
    simp only [if_pos rfl, Finset.sum_ite_eq, Finset.mem_erase, ne_eq, not_true_eq_false,
      false_and, if_false, Finset.sum_const_zero, zero_add, ite_true, if_true]
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [show ∑ m, G.μ x m = G.μX x from rfl, hG.μ_right]
    simp only [eta, μX]
    have h2 : (2 : ℝ) - α ≠ 0 := by linarith
    field_simp
    ring
  · simp only [if_neg hy, Finset.sum_const_zero, add_zero, mul_zero, zero_add]
    rw [Finset.sum_ite_eq]
    simp [hy]

/-- BVY, `clm:dependency-breaking-2` (line 588): the marginal of `P̂` on `(X, Y)` is `μ`
(and each of the two halves `D = A`, `D = B` contributes `μ/2`, i.e. `P̂_{XY|D} = μ`). -/
theorem IsAnchored.pHat_marginal (hα0 : 0 < α) (hα1 : α < 1) (x : X) (y : Y) :
    ∑ ω, G.pHat α x₀ y₀ ω x y = G.μ x y := by
  rw [Fintype.sum_sum_type, hG.sum_pHat_inl hα0 hα1, hG.sum_pHat_inr hα0 hα1]
  ring

end Anchored

/-- BVY, `clm:dependency-breaking-1` (line 577): conditioned on `(D, M)`, `X` and `Y` are
independent, in the form `P̂(ω, x, y) P̂(ω) = P̂(ω, x) P̂(ω, y)` (no division needed). Holds when
`μ_X(m) > 0` for every `m` with `P̂(D = A, M = m) > 0`; we state it with the conditional of `Y`
normalised, which is the case whenever `μ_X(m) ≠ 0`. -/
theorem pHat_condIndep (ω : X ⊕ Y) (hX : ∑ x, G.pXgivenDM α x₀ ω x = 1)
    (hY : ∑ y, G.pYgivenDM α y₀ ω y = 1) (x : X) (y : Y) :
    G.pHat α x₀ y₀ ω x y * (∑ x', ∑ y', G.pHat α x₀ y₀ ω x' y') =
      (∑ y', G.pHat α x₀ y₀ ω x y') * (∑ x', G.pHat α x₀ y₀ ω x' y) := by
  simp only [pHat_eq, ← Finset.mul_sum, ← Finset.sum_mul, hX, hY]
  ring

/-- The conditional `P̂_{Y | D = A, M = m}` sums to one whenever `μ_X(m) ≠ 0`. -/
theorem sum_condYX {m : X} (h : G.μX m ≠ 0) : ∑ y, G.condYX m y = 1 := by
  simp only [condYX, ← Finset.sum_div]; exact div_self h

/-- The conditional `P̂_{X | D = B, M = m}` sums to one whenever `μ_Y(m) ≠ 0`. -/
theorem sum_condXY {m : Y} (h : G.μY m ≠ 0) : ∑ x, G.condXY m x = 1 := by
  simp only [condXY, ← Finset.sum_div]; exact div_self h

/-! ### The `n`-fold measure `P` -/

/-- The measure `P` of BVY (lines 604–616) for `n` copies and a strategy with correlation
`corr` for `Gⁿ`: `P(ω, x, y, a, b) = ∏ᵢ P̂(ωᵢ, xᵢ, yᵢ) · ⟨ψ| A_x(a) ⊗ B_y(b) |ψ⟩`. -/
noncomputable def bigP {n : ℕ} (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (ω : Fin n → X ⊕ Y) (x : Fin n → X) (y : Fin n → Y) (a : Fin n → A) (b : Fin n → B) : ℝ :=
  (∏ i, G.pHat α x₀ y₀ (ω i) (x i) (y i)) * corr x y a b

/-- BVY, `claim:abxy` (line 626): the marginal of `P` on `(X, Y, A, B)` is the question–answer
distribution of `Gⁿ` under the strategy. -/
theorem bigP_marginal {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} (hG : G.IsAnchored α x₀ y₀)
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ}
    (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (x : Fin n → X) (y : Fin n → Y) (a : Fin n → A) (b : Fin n → B) :
    ∑ ω, G.bigP α x₀ y₀ corr ω x y a b = (G.pow n).μ x y * corr x y a b := by
  simp only [bigP, ← Finset.sum_mul, μ_pow]
  congr 1
  rw [← Fintype.prod_sum (fun i ω => G.pHat α x₀ y₀ ω (x i) (y i))]
  exact Finset.prod_congr rfl fun i _ => hG.pHat_marginal hα0 hα1 (x i) (y i)

end Game

end MIPStar
