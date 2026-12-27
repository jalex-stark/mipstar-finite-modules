import LeanMipstar.ParRep.Section4Statements
import LeanMipstar.QInfo.EntropyRel

/-!
# The conditioned states `ξ`, `λ` of BVY `lem:unitary_bounds` (anchoring paper, lines 1090–1112)

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), proof of `lem:unitary_bounds`: the states
`Ξ`, `Λ` (`eq:Xi-def`, `eq:Lambda-def`, line 1090), conditioned on `W_C` and then on
`Ω = ω`, `A_C B_C = (a_C, b_C)` and `Y_i = y` (resp. `X_i = x`), reduced to `E_A` (resp. `E_B`).

**Modelling choice.** We define the reduced states by the paper's explicit conditioned sum
(proof of `clm:xi-purification`, line 1271), *normalised by its own trace*: for
`ω = (ω_{-i}, ω_i)`,
`ξ^{E_A}_{r,ω_i,y} = (∑_{𝐲 | 𝐲_i = y} P(𝐲) ⟨ψ| A_ω(a_C) ⊗ B_𝐲(b_C) |ψ⟩)⁻¹ ·
  ∑_{𝐲 | 𝐲_i = y} P(𝐲) tr_{E_B} (√A_ω(a_C) ⊗ √B_𝐲(b_C)) |ψ⟩⟨ψ| (…)†`,
with `P(𝐲) = P_{𝐘 | Ω_{-i} = ω_{-i}, Y_i = y}(𝐲)` (`GammaReal.qY`); this is `condRedA`.
The paper normalises by `P_{Ω Y_i A_C B_C}(ω, y, a_C, b_C)` and checks (line 1275) that this
is the trace, so the two agree; the factor `P_{Ω Y_i}(ω, y)` cancels. Where the trace is `0`
(a zero-probability conditioning event) the state is the zero matrix (Lean's `0⁻¹ = 0`), the
same convention as `phiTilde` (whose `γ⁻¹` is `0` when `γ = 0`).

The tuple `r : RR C X Y A B i` is `r_{-i} = (t, ω_{-i}, a_C, b_C)`; the value `ω_i` is passed
separately as `o : X ⊕ Y` (`inl x` is `(A, x)`, `inr y` is `(B, y)`), so that the paper's
`ξ_{r_{-i}, x, y}` is `xiEA … r (.inl x) y` and `λ_{r_{-i}, x, y}` is `lamEB … r (.inr y) x`.

* `condRedA`, `condRedB`: the generic conditioned reduced states.
* `opAo`, `opBo`: `A_ω(a_C)`, `B_ω(b_C)` for `ω = (ω_{-i}, o)`.
* `xiEA`, `lamEB`: `ξ^{E_A}_{r, o, y}`, `λ^{E_B}_{r, o, x}`.
* `xiYE`, `lamXE`: the cq-states `ξ_r^{Y_i E_A}`, `λ_r^{X_i E_B}` (line 1176), classical register
  first (`Y × ι`), weights `P_{Y_i | R = r, W_C}` written as normalised
  `P_{Y_i | Ω_i}(y) ⟨ψ| A_ω ⊗ B_{ω_{-i}, y} |ψ⟩` (`= 0` where the normaliser vanishes).
* `lawOR`: `P_{Ω_i R_{-i} | W_C}(o, r)`.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42

open SkewReal BVYStates GammaReal QInfo

section Generic

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The reduced state on `E_A` of the paper's explicit conditioned sum (proof of
`clm:xi-purification`, line 1271): `(∑ q ⟨ψ|S ⊗ F|ψ⟩)⁻¹ ∑_υ q υ tr_B (√S ⊗ √(F υ))[ψ]`.
Normalised by its trace (`0` if the trace is `0`). -/
noncomputable def condRedA {Υ : Type*} [Fintype Υ] (S : Matrix ιA ιA ℂ) (q : Υ → ℝ)
    (F : Υ → Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) : Matrix ιA ιA ℂ :=
  (((∑ υ, q υ * expect ψ (S ⊗ₖ F υ))⁻¹ : ℝ) : ℂ) •
    ∑ υ, ((q υ : ℝ) : ℂ) • traceB (pureState (phiState S (F υ) ψ))

/-- The `E_B` analogue of `condRedA` (the `λ` states, `eq:Lambda-def`): the Alice operator is
averaged, Bob's is fixed. -/
noncomputable def condRedB {Ξ : Type*} [Fintype Ξ] (T : Matrix ιB ιB ℂ) (p : Ξ → ℝ)
    (F : Ξ → Matrix ιA ιA ℂ) (ψ : ιA × ιB → ℂ) : Matrix ιB ιB ℂ :=
  (((∑ ξ, p ξ * expect ψ (F ξ ⊗ₖ T))⁻¹ : ℝ) : ℂ) •
    ∑ ξ, ((p ξ : ℝ) : ℂ) • traceA (pureState (phiState (F ξ) T ψ))

/-- Normalise nonnegative weights to a distribution (`0` if they sum to `0`). -/
noncomputable def normW {Z : Type*} [Fintype Z] (u : Z → ℝ) (z : Z) : ℝ := u z / ∑ z', u z'

end Generic

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

section Defs

variable (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `A_𝐱(a_C)` (`eq:states-operators-1`) at the `a_C` recorded in `r`. -/
noncomputable def aliceC {i : COut C} (r : RR C X Y A B i) (x : Fin n → X) : Matrix ιA ιA ℂ :=
  margOp (rIn C) (St.alice x).E r.2.2.1

/-- `B_𝐲(b_C)` (`eq:states-operators-1`) at the `b_C` recorded in `r`. -/
noncomputable def bobC {i : COut C} (r : RR C X Y A B i) (y : Fin n → Y) : Matrix ιB ιB ℂ :=
  margOp (rIn C) (St.bob y).E r.2.2.2

/-- `A_ω(a_C) = 𝔼_{𝐗 | Ω = ω} A_𝐗(a_C)` for `ω = (ω_{-i}, o)` (used in `eq:Xi-def`): for
`o = (A, x)` this is `A_{ω_{-i}, ⊥/x}` (`eq:states-operators-3`, as the paper notes in the proof
of `clm:xi-purification`); for `o = (B, y)`, `X_i ∼ μ_{X|Y=y}`. -/
noncomputable def opAo {i : COut C} (r : RR C X Y A B i) : X ⊕ Y → Matrix ιA ιA ℂ
  | .inl x => opAbx G α x₀ C St r x
  | .inr y => avgOp (G.condXY y) (opA G α x₀ C St r)

/-- `B_ω(b_C)` for `ω = (ω_{-i}, o)` (used in `eq:Lambda-def`): `B_{ω_{-i}, ⊥/y}` for
`o = (B, y)`, and the `μ_{Y|X=x}`-average of `B_{ω_{-i}, y'}` for `o = (A, x)`. -/
noncomputable def opBo {i : COut C} (r : RR C X Y A B i) : X ⊕ Y → Matrix ιB ιB ℂ
  | .inl x => avgOp (G.condYX x) (opB G α x₀ y₀ C St r)
  | .inr y => opBby G α x₀ y₀ C St r y

/-- `ξ^{E_A}_{r, o, y}`: `ξ` conditioned on `Ω = (ω_{-i}, o)`, `A_C B_C = (a_C, b_C)`,
`Y_i = y`, reduced to `E_A` (line 1112; explicit form line 1271). The paper's
`ξ^{E_A}_{r_{-i}, x, y}` is `o = inl x`, and `ξ^{E_A}_{r_{-i}, x, ⊥}` is `y = y₀`. -/
noncomputable def xiEA {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) (y : Y) :
    Matrix ιA ιA ℂ :=
  condRedA (opAo G α x₀ C St r o) (qY G α y₀ i.1 (oFull x₀ C r) y) (bobC C St r) St.ψ

/-- `λ^{E_B}_{r, o, x}`: `λ` conditioned on `Ω = (ω_{-i}, o)`, `A_C B_C`, `X_i = x`, reduced to
`E_B` (line 1112). The paper's `λ^{E_B}_{r_{-i}, x, y}` is `o = inr y`. -/
noncomputable def lamEB {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) (x : X) :
    Matrix ιB ιB ℂ :=
  condRedB (opBo G α x₀ y₀ C St r o) (pX G α x₀ i.1 (oFull x₀ C r) x) (aliceC C St r) St.ψ

/-- `P_{Y_i | R = r, W_C}` for `r = (r_{-i}, o)`, as the normalised
`P_{Y_i | Ω_i = o}(y) · P(a_C, b_C | Ω = ω, Y_i = y)` (Bayes), the latter being
`⟨ψ| A_ω(a_C) ⊗ B_{ω_{-i}, y}(b_C) |ψ⟩` (line 1275). -/
noncomputable def wYi {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) : Y → ℝ :=
  normW fun y => G.pYgivenDM α y₀ o y *
    expect St.ψ (opAo G α x₀ C St r o ⊗ₖ opB G α x₀ y₀ C St r y)

/-- `P_{X_i | R = r, W_C}`, the `λ` analogue of `wYi`. -/
noncomputable def wXi {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) : X → ℝ :=
  normW fun x => G.pXgivenDM α x₀ o x *
    expect St.ψ (opA G α x₀ C St r x ⊗ₖ opBo G α x₀ y₀ C St r o)

/-- The cq-state `ξ_r^{Y_i E_A} = 𝔼_{Y_i | R = r, W_C} |y⟩⟨y| ⊗ ξ^{E_A}_{r, y}` (line 1176). -/
noncomputable def xiYE {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) :
    Matrix (Y × ιA) (Y × ιA) ℂ :=
  cqState (wYi G α x₀ y₀ C St r o) (xiEA G α x₀ y₀ C St r o)

/-- The cq-state `λ_r^{X_i E_B} = 𝔼_{X_i | R = r, W_C} |x⟩⟨x| ⊗ λ^{E_B}_{r, x}`. -/
noncomputable def lamXE {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) :
    Matrix (X × ιB) (X × ιB) ℂ :=
  cqState (wXi G α x₀ y₀ C St r o) (lamEB G α x₀ y₀ C St r o)

/-- `P_{Ω_i R_{-i} | W_C}(o, r) = ∑_q P_{Ω_i Q_i R_{-i} | W_C}` (so `∑_o lawOR = lawR`). -/
noncomputable def lawOR (i : COut C) (o : X ⊕ Y) (r : RR C X Y A B i) : ℝ :=
  ∑ q, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, q), r)

end Defs

end MIPStar.BVY4.L42
