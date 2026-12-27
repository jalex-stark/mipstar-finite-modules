import LeanMipstar.ParRep.L42States
import LeanMipstar.QInfo.TraceNorm

/-!
# The two information-theoretic claims of BVY `lem:unitary_bounds` (stated, not proved)

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), lines 1115–1170.

* `XiChangeX`: `claim:xi-change-x` (`eq:xi-change-1`, `eq:xi-change-2`, line 1118).
* `XiChangeY`: `claim:xi-change-y` (`eq:E_A_1`, `eq:E_A_2`, line 1169).

Both are stated as `∃ K, 0 < K ∧ ForallSetup …` (the paper's `O(·)` with a universal constant).
`𝔼_I` is `avgI` (or its `EReal` form), `𝔼_{R | W_C}` is `∑_o ∑_r lawOR` (the full `R = (R_{-i},
Ω_i)`), `𝔼_{R_{-i} | W_C}` is `∑_r lawR`, `𝔼_{XY}` is `∑ μ`. States at zero-probability
conditioning events are `0` (see `L42States`); they enter with weight `lawOR` or with the
weight `lawR · μ`, and their trace distance to a state is at most `1`.
-/

open Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MIPStar.BVY4.L42

open SkewReal BVYStates GammaReal QInfo

/-- BVY `claim:xi-change-x` (line 1115): `eq:xi-change-1`
`𝔼_I 𝔼_{R | W_C} I(Y_i ; E_A)_{ξ_R} = O(δ)` and `eq:xi-change-2`
`𝔼_I 𝔼_{R | W_C} I(X_i ; E_B)_{λ_R} = O(δ)`. Stated in `EReal` (the type of `mutualInfo`), so
no finiteness side condition is needed; `R = (R_{-i}, Ω_i)` is summed as `∑_o ∑_r lawOR`. -/
def XiChangeX : Prop :=
  ∃ K : ℝ, 0 < K ∧ ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
      G α x₀ y₀ {n} C hG hα0 hα1 St =>
    (((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) * ∑ i, ∑ o, ∑ r,
        ((lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : ℝ) : EReal) *
          mutualInfo (xiYE G α x₀ y₀ C St r o) ≤
      ((K * deltaC C G α x₀ y₀ St.corr : ℝ) : EReal)) ∧
    (((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) * ∑ i, ∑ o, ∑ r,
        ((lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : ℝ) : EReal) *
          mutualInfo (lamXE G α x₀ y₀ C St r o) ≤
      ((K * deltaC C G α x₀ y₀ St.corr : ℝ) : EReal))

/-- BVY `claim:xi-change-y` (line 1166): `eq:E_A_1`
`𝔼_I 𝔼_{R_{-i} | W_C} 𝔼_{XY ∼ μ} ‖ξ^{E_A}_{r,x,y} − ξ^{E_A}_{r,x,⊥}‖₁² = O(√δ/α⁴)` and `eq:E_A_2`
`𝔼_I 𝔼_{R_{-i} | W_C} 𝔼_{XY ∼ μ} ‖λ^{E_B}_{r,x,y} − λ^{E_B}_{r,⊥,y}‖₁² = O(√δ/α⁴)`, with `⊥` the
anchor (`y₀`, resp. `x₀`). -/
def XiChangeY : Prop :=
  ∃ K : ℝ, 0 < K ∧ ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
      G α x₀ y₀ {n} C hG hα0 hα1 St =>
    avgI C (fun i => ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        traceNorm (xiEA G α x₀ y₀ C St r (.inl x) y - xiEA G α x₀ y₀ C St r (.inl x) y₀) ^ 2) ≤
      K * deltaC C G α x₀ y₀ St.corr ^ (1 / 2 : ℝ) / α ^ 4 ∧
    avgI C (fun i => ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        traceNorm (lamEB G α x₀ y₀ C St r (.inr y) x - lamEB G α x₀ y₀ C St r (.inr y) x₀) ^ 2) ≤
      K * deltaC C G α x₀ y₀ St.corr ^ (1 / 2 : ℝ) / α ^ 4

end MIPStar.BVY4.L42
