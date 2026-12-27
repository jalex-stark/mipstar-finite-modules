import LeanMipstar.ParRep.GammaReal
import LeanMipstar.ParRep.Statement

/-!
# Statements of BVY Sections 4–5 (anchoring paper, lines 887–1773)

This file only *states* the results of Sections 4 and 5 of Bavarian–Vidick–Yuen (anchored
parallel repetition, `scratch/refs/bvy/anchoring-arxiv.tex`), as named `Prop`s, on top of the
Section 3 objects (`SkewReal.realSetup`, `GammaReal.pX`, `GammaReal.qY`, `BVYStates.phiTilde`).

## Fixed data (the `variable`s below)

`G` is an `α`-anchored game (`hG : G.IsAnchored α x₀ y₀`, `0 < α < 1`), `St` a strategy for `Gⁿ`
on `ℂ^ιA ⊗ ℂ^ιB`, `C ⊆ [n]` a set of coordinates. A coordinate `i ∉ C` is an element of
`COut C`; `R_{-i} = (T₀, Ω_{-i}, (A_C, B_C))` is `RR C i` (`Skew.SkewSetup.Rm`), with
`T₀ = (X_C, Y_C)`, `Ω_{-i}` the dependency-breaking variable on `[n] ∖ (C ∪ {i})`.

## Definitions (Section 4)

* `lawR`, `lawRbot`: `P_{R_{-i} | W_C}` and `P_{R_{-i} | X_i Y_i = (⊥,⊥), W_C}`.
* `opA r s`, `opB r y`: `A_{ω_{-i}, s}(a_C)` and `B_{ω_{-i}, y}(b_C)` of `eq:states-operators-2`
  (the `a_C, b_C, ω_{-i}` are read off `r`); `opAbx r x = A_{ω_{-i}, ⊥/x}(a_C)`.
* `phiT r s y = Φ̃_{r,s,y}`, `gam r s y = γ_{r,s,y}`, and their `⊥/x` versions `phiTbx`, `gamBx`.
* `hatA`, `hatB`: the operators `Â_{r,x}(a_i)`, `B̂_{r,y}(b_i)` of the main lemma (line 1610).
* `lawFull`: `P_{X_i Y_i R_{-i} A_i B_i | W_C}`; `qLaw`: the answer law of the strategy `S_r`.

## Named hypotheses

`UnitaryBounds` (`lem:unitary_bounds`), `NormsAreClose` (`lem:norms-are-close`),
`LocalUnitaries` (`prop:local_unitaries`), `MainLemma` (`lem:anchorpr_main_lemma`),
`SubsetProp` (`prop:subset`), `AnchorPRQuantum` (`thm:anchorpr_quantum`), and the proved
implication `anchoredParallelRepetition_of_anchorPRQuantum`.

Conventions: every `O(·)` is an explicit constant `K` quantified as `∃ K, 0 < K ∧ ∀ …`;
`𝔼_I` is `(1/m) ∑_{i ∉ C}` with `m = n - |C|`; "with probability `≥ 1 - K t` over `i`" is
`#{i ∉ C | ¬ good i} ≤ K t m`; `‖·‖` on vectors is the Euclidean norm `vnorm`; divisions by a
possibly-zero quantity use Lean's `t / 0 = 0` (each docstring says where the paper assumes
positivity instead).
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false

namespace MIPStar

namespace BVY4

open SkewReal BVYStates GammaReal Skew.SkewSetup

/-- The Euclidean norm `‖v‖ = √⟨v, v⟩` of a vector `v : ι → ℂ` (the sup norm is Lean's default
on function types, so the paper's `‖·‖` is written out). -/
noncomputable def vnorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := √((star v ⬝ᵥ v).re)

/-- The pseudo-inverse square root `P^{-1/2}` (inverse square root on the support of `P`, `0` on
its kernel), as used for `A_{ω,x}(a_C)^{-1/2}` in the main lemma (line 1610). Since
`(0 : ℝ) ^ (-1/2) = 0` in Lean, this is `cfc (t ↦ t ^ (-1/2))`. -/
noncomputable def pinvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) P

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- `R_{-i} = (T₀, Ω_{-i}, (A_C, B_C))` for `i ∉ C` (BVY line 650 / `eq:delta` setup), with
`T₀ = (X_C, Y_C)`. -/
abbrev RR {n : ℕ} (C : Finset (Fin n)) (X Y A B : Type*) (i : COut C) : Type _ :=
  Rm (COut C) (X ⊕ Y) (CIn C → X × Y) ((CIn C → A) × (CIn C → B)) i

section Defs

variable (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `𝔼_I f = (1/m) ∑_{i ∉ C} f i`, `m = n - |C|` (the paper's `Ex_I`, e.g. line 895). -/
noncomputable def avgI (f : COut C → ℝ) : ℝ := (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, f i

/-- The full dependency-breaking tuple `o : [n] → DBVal` determined by `r = (t, ω_{-i}, v)`:
`o_C = t`, `o_j = (A, ω_j)` for `j ∉ C ∪ {i}`; the entry at `i` is a dummy (`(A, x₀)`), which
`GammaReal.pX`/`qY` never read (they use only `o_{-i}`). -/
noncomputable def oFull {i : COut C} (r : RR C X Y A B i) : Fin n → Game.DBVal X Y :=
  oOf C r.1 (ins i (Sum.inl x₀) r).1.2

/-- BVY line 895: `P_{R_{-i} | W_C}(r) = ∑_{ω_i, q} P_{Ω_i Q_i R_{-i} | W_C}`. -/
noncomputable def lawR (i : COut C) (r : RR C X Y A B i) : ℝ :=
  ∑ o, ∑ q, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, q), r)

/-- BVY line 1081: `P_{R_{-i} | X_i Y_i = (⊥,⊥), W_C}` (`= 0` where
`P(X_i Y_i = (⊥,⊥), W_C) = 0`). -/
noncomputable def lawRbot (i : COut C) (r : RR C X Y A B i) : ℝ :=
  (realSetup C hG hα0 hα1 St.corr_isProb).condRQ i (x₀, y₀) r

/-- `eq:states-operators-2` (line 860s): `A_{ω_{-i}, s}(a_C) = 𝔼_{X | ω_{-i}, X_i = s} A_X(a_C)`. -/
noncomputable def opA {i : COut C} (r : RR C X Y A B i) (s : X) : Matrix ιA ιA ℂ :=
  avgOp (pX G α x₀ i.1 (oFull x₀ C r) s) fun x => margOp (rIn C) (St.alice x).E r.2.2.1

/-- `eq:states-operators-2`: `B_{ω_{-i}, y}(b_C) = 𝔼_{Y | ω_{-i}, Y_i = y} B_Y(b_C)`. -/
noncomputable def opB {i : COut C} (r : RR C X Y A B i) (y : Y) : Matrix ιB ιB ℂ :=
  avgOp (qY G α y₀ i.1 (oFull x₀ C r) y) fun y' => margOp (rIn C) (St.bob y').E r.2.2.2

/-- `A_{ω_{-i}, ⊥/x}(a_C) = η A_{ω_{-i},⊥} + (1 - η) A_{ω_{-i},x}` (`eq:states-operators-3`). -/
noncomputable def opAbx {i : COut C} (r : RR C X Y A B i) (x : X) : Matrix ιA ιA ℂ :=
  mixOp (Game.eta α) (opA G α x₀ C St r x₀) (opA G α x₀ C St r x)

/-- `B_{ω_{-i}, ⊥/y}(b_C)`, the Bob analogue of `opAbx`. -/
noncomputable def opBby {i : COut C} (r : RR C X Y A B i) (y : Y) : Matrix ιB ιB ℂ :=
  mixOp (Game.eta α) (opB G α x₀ y₀ C St r y₀) (opB G α x₀ y₀ C St r y)

/-- `eq:def-psitt`: `Φ̃_{r,s,y} = γ_{r,s,y}⁻¹ (A^{1/2} ⊗ B^{1/2}) ψ`; `s = x₀` is `⊥`. -/
noncomputable def phiT {i : COut C} (r : RR C X Y A B i) (s : X) (y : Y) : ιA × ιB → ℂ :=
  phiTilde (opA G α x₀ C St r s) (opB G α x₀ y₀ C St r y) St.ψ

/-- `eq:def-psitt` with Alice's question `⊥/x`: `Φ̃_{r,⊥/x,y}`. -/
noncomputable def phiTbx {i : COut C} (r : RR C X Y A B i) (x : X) (y : Y) : ιA × ιB → ℂ :=
  phiTilde (opAbx G α x₀ C St r x) (opB G α x₀ y₀ C St r y) St.ψ

/-- `γ_{r,s,y} = ‖(A^{1/2} ⊗ B^{1/2}) ψ‖` (line 870s; `gamma_def_1`). -/
noncomputable def gam {i : COut C} (r : RR C X Y A B i) (s : X) (y : Y) : ℝ :=
  gammaN (opA G α x₀ C St r s) (opB G α x₀ y₀ C St r y) St.ψ

/-- `γ_{r,⊥/x,y}` (`gamma_def_3`). -/
noncomputable def gamBx {i : COut C} (r : RR C X Y A B i) (x : X) (y : Y) : ℝ :=
  gammaN (opAbx G α x₀ C St r x) (opB G α x₀ y₀ C St r y) St.ψ

/-- `A_{ω_{-i},x}(a) = 𝔼_{X | ω_{-i}, X_i = x} A_X(a)` for a full answer tuple `a`. -/
noncomputable def opAfull {i : COut C} (r : RR C X Y A B i) (x : X) (a : Fin n → A) :
    Matrix ιA ιA ℂ :=
  avgOp (pX G α x₀ i.1 (oFull x₀ C r) x) fun x' => (St.alice x').E a

/-- `B_{ω_{-i},y}(b)` for a full answer tuple `b`. -/
noncomputable def opBfull {i : COut C} (r : RR C X Y A B i) (y : Y) (b : Fin n → B) :
    Matrix ιB ιB ℂ :=
  avgOp (qY G α y₀ i.1 (oFull x₀ C r) y) fun y' => (St.bob y').E b

/-- Main lemma, line 1610: `Â_{r,x}(a_i) = ∑_{a | a_i, a_C} A_{ω,x}(a_C)^{-1/2} A_{ω,x}(a)
A_{ω,x}(a_C)^{-1/2}`, with the pseudo-inverse square root (`pinvSqrt`). -/
noncomputable def hatA {i : COut C} (r : RR C X Y A B i) (x : X) (ai : A) : Matrix ιA ιA ℂ :=
  ∑ a with a i.1 = ai ∧ rIn C a = r.2.2.1,
    pinvSqrt (opA G α x₀ C St r x) * opAfull G α x₀ C St r x a * pinvSqrt (opA G α x₀ C St r x)

/-- Main lemma, line 1610: `B̂_{r,y}(b_i)`. -/
noncomputable def hatB {i : COut C} (r : RR C X Y A B i) (y : Y) (bi : B) : Matrix ιB ιB ℂ :=
  ∑ b with b i.1 = bi ∧ rIn C b = r.2.2.2,
    pinvSqrt (opB G α x₀ y₀ C St r y) * opBfull G α x₀ y₀ C St r y b *
      pinvSqrt (opB G α x₀ y₀ C St r y)

/-- The answer law `Q_{AB | r,x,y}(a,b) = ⟨Φ̃_{r,⊥,⊥}| Ã_x(a) ⊗ B̃_y(b) |Φ̃_{r,⊥,⊥}⟩` of the
strategy `S_r` (line 1605), `Ã_x(a) = U† Â_{r,x}(a) U`, `B̃_y(b) = V† B̂_{r,y}(b) V`. -/
noncomputable def qLaw {i : COut C} (r : RR C X Y A B i) (U : Matrix ιA ιA ℂ)
    (V : Matrix ιB ιB ℂ) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  expect (phiT G α x₀ y₀ C St r x₀ y₀)
    ((Uᴴ * hatA G α x₀ C St r x a * U) ⊗ₖ (Vᴴ * hatB G α x₀ y₀ C St r y b * V))

/-- `P_{X_i Y_i R_{-i} A_i B_i | W_C}` (main lemma, line 1648), computed directly from
`P = Game.bigP` and `𝟙[W_C]`, normalised by `P(W_C)` (`= 0` if `P(W_C) = 0`). -/
noncomputable def lawFull (i : COut C) (p : (X × Y) × RR C X Y A B i × (A × B)) : ℝ :=
  (∑ ω, ∑ xs, ∑ ys, ∑ as, ∑ bs,
    if xs i.1 = p.1.1 ∧ ys i.1 = p.1.2 ∧ as i.1 = p.2.2.1 ∧ bs i.1 = p.2.2.2 ∧
        p.2.1.1 = (fun c => (xs c.1, ys c.1)) ∧ (∀ j, p.2.1.2.1 j = ω j.1.1) ∧
        p.2.1.2.2 = (rIn C as, rIn C bs) then
      G.bigP α x₀ y₀ St.corr ω xs ys as bs * winC C G xs ys as bs else 0) /
    probWC C G α x₀ y₀ St.corr

/-- The model joint law of the main lemma: `P_{R_{-i}|W_C}(r) μ(x,y) Q_{AB|r,x,y}(a,b)`, with
unitaries `U i r x`, `V i r y`. -/
noncomputable def lawModel (i : COut C)
    (U : (i : COut C) → RR C X Y A B i → X → Matrix ιA ιA ℂ)
    (V : (i : COut C) → RR C X Y A B i → Y → Matrix ιB ιB ℂ)
    (p : (X × Y) × RR C X Y A B i × (A × B)) : ℝ :=
  lawR G α x₀ y₀ C hG hα0 hα1 St i p.2.1 * G.μ p.1.1 p.1.2 *
    qLaw G α x₀ y₀ C St p.2.1 (U i p.2.1 p.1.1) (V i p.2.1 p.1.2) p.1.1 p.1.2 p.2.2.1 p.2.2.2

/-- The left side of `prop:local_unitaries` (line 895):
`𝔼_I 𝔼_{R_{-i}|W_C} 𝔼_{XY} ‖(U_{r,x} ⊗ V_{r,y}) Φ̃_{r,⊥,⊥} - Φ̃_{r,x,y}‖`. -/
noncomputable def luErr (U : (i : COut C) → RR C X Y A B i → X → Matrix ιA ιA ℂ)
    (V : (i : COut C) → RR C X Y A B i → Y → Matrix ιB ιB ℂ) : ℝ :=
  avgI C fun i => ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
    vnorm ((U i r x ⊗ₖ V i r y) *ᵥ phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y)

end Defs

/-! ### The symmetric form `eq:psi-sym` -/

/-- BVY `eq:psi-sym` (line 535): `|ψ⟩ = ∑_j √λ_j |v_j⟩|v_j⟩` on `ℂ^ι ⊗ ℂ^ι`, for an orthonormal
basis `{v_j}` of `ℂ^ι` (an orthonormal family of `|ι|` vectors, written out as
`∑_a conj(v_j a) v_k a = δ_{jk}`) and nonnegative `λ_j`. -/
def IsSymState {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι × ι → ℂ) : Prop :=
  ∃ (v : ι → ι → ℂ) (lam : ι → ℝ),
    (∀ j k, ∑ a, star (v j a) * v k a = if j = k then 1 else 0) ∧ (∀ j, 0 ≤ lam j) ∧
    ∀ a b, ψ (a, b) = ∑ j, ((√(lam j) : ℝ) : ℂ) * v j a * v j b

/-- The reduced density of `ψ` on the first system, `ρ_A(a, a') = ∑_b ψ(a,b) conj ψ(a',b)`. -/
noncomputable def redA {ι : Type*} [Fintype ι] (ψ : ι × ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a a' => ∑ b, ψ (a, b) * star (ψ (a', b))

/-- The reduced density of `ψ` on the second system, `ρ_B(b, b') = ∑_a ψ(a,b) conj ψ(a,b')`. -/
noncomputable def redB {ι : Type*} [Fintype ι] (ψ : ι × ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun b b' => ∑ a, ψ (a, b) * star (ψ (a, b'))

/-- A state of the form `eq:psi-sym` is invariant under swapping the two systems. -/
theorem IsSymState.swap {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : ι × ι → ℂ}
    (h : IsSymState ψ) (a b : ι) : ψ (a, b) = ψ (b, a) := by
  obtain ⟨v, lam, -, -, hψ⟩ := h
  rw [hψ, hψ]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Line 1087: for a state of the form `eq:psi-sym` the two reduced densities coincide, so "the
reduced density `ρ` of `ψ` on either system" is well defined. -/
theorem IsSymState.redA_eq_redB {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : ι × ι → ℂ}
    (h : IsSymState ψ) : redA ψ = redB ψ := by
  ext a a'
  simp only [redA, redB, Matrix.of_apply, h.swap _ a, h.swap _ a']

/-- The reduction used at line 1585 ("assume without loss of generality that `ψ` is symmetric"):
every strategy on `ℂ^ι ⊗ ℂ^ι` has the same correlation as a strategy on `ℂ^ι ⊗ ℂ^ι` whose state
has the form `eq:psi-sym` (Schmidt decomposition, then a unitary on the second player's side
conjugating Bob's POVMs). Stated, not proved here. -/
def SymReduction : Prop :=
  ∀ (X Y A B : Type) [Fintype A] [Fintype B] (ι : Type) [Fintype ι] [DecidableEq ι]
    (S : QStrategy X Y A B ι ι), ∃ S' : QStrategy X Y A B ι ι, S'.corr = S.corr ∧ IsSymState S'.ψ

/-! ### The named hypotheses -/

/-- The data and side conditions common to every Section 4 statement: an `α`-anchored game
(`0 < α < 1`, as Section 3 needs), a strategy for `Gⁿ`, `C` with `|C| < n` (so `[n] ∖ C ≠ ∅`)
and `P(W_C) > 0` (so `δ` of `eq:delta` is finite). Both players act on the same space `ℂ^ι`
and the state has the symmetric form `eq:psi-sym` (`IsSymState`), which the paper fixes for
Sections 3–4 (line 535) and uses at line 1087. Written as a function of the conclusion. -/
def ForallSetup (P : ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))
    (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ι ι), Prop) : Prop :=
  ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) (n : ℕ) (C : Finset (Fin n))
    (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ι ι),
    C.card < n → 0 < probWC C G α x₀ y₀ St.corr → IsSymState St.ψ → P G α x₀ y₀ C hG hα0 hα1 St

open Classical in
/-- BVY `lem:unitary_bounds` (line 1069), constant `K`: for all but a `K δ^{1/16}` fraction of
`i ∉ C` there are unitaries `U_{r,x}` on `ℂ^ι` and `V_{r,y}`, `V_{r,x,y}` on `ℂ^ι` with

* `eq:ux_bound`: `𝔼_{R|W_C} 𝔼_{X∼μ_X} ‖(U_{r,x} ⊗ I) Φ̃_{r,⊥,⊥} - Φ̃_{r,x,⊥}‖ ≤ K δ^{1/16}/α^{5/4}`;
* `eq:vy_bound`: `𝔼_{R|W_C} 𝔼_{Y∼μ_Y} ‖(I ⊗ V_{r,y}) Φ̃_{r,⊥,⊥} - Φ̃_{r,⊥,y}‖ ≤ K δ^{1/16}/α^{5/4}`;
* `eq:vxy_bound`: `𝔼_{R|W_C} 𝔼_{XY∼μ} ‖(I ⊗ V_{r,x,y}) Φ̃_{r,⊥/x,y} - Φ̃_{r,⊥/x,⊥}‖
  ≤ K δ^{1/16}/α^{5/4}`.

Reading: the paper writes `𝔼_Y`, `𝔼_{XY}` without `𝔼_R` in the last two; we average over
`R_{-i} | W_C` in all three (as in the first and as used in 4.4). Unitaries are elements of
`Matrix.unitaryGroup`. -/
def UnitaryBounds : Prop :=
  ∃ K : ℝ, 0 < K ∧ ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
      G α x₀ y₀ {n} C hG hα0 hα1 St =>
    ((Finset.univ.filter fun i : COut C => ¬ ∃
        (U : RR C X Y A B i → X → Matrix.unitaryGroup ι ℂ)
        (V : RR C X Y A B i → Y → Matrix.unitaryGroup ι ℂ)
        (W : RR C X Y A B i → X → Y → Matrix.unitaryGroup ι ℂ),
        (∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, G.μX x *
          vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
              phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y₀) ≤
          K * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ)) ∧
        (∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ y, G.μY y *
          vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
              phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x₀ y) ≤
          K * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ)) ∧
        (∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
          vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (W r x y : Matrix ι ι ℂ)) *ᵥ
              phiTbx G α x₀ y₀ C St r x y - phiTbx G α x₀ y₀ C St r x y₀) ≤
          K * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ))).card : ℝ) ≤
      K * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) * ((n - C.card : ℕ) : ℝ)

open Classical in
/-- BVY `lem:norms-are-close` (line 1081), constant `K`: for all but a `K δ^{1/4}` fraction of
`i ∉ C`,

* `𝔼_{XY∼μ} 𝔼_{R|⊥,⊥,W_C} |1 - γ_{r,x,y}/γ_{r,⊥,⊥}|² ≤ K δ^{1/4}/α²`, and
* `𝔼_{XY∼μ} 𝔼_{R|⊥,⊥,W_C} |1 - γ_{r,⊥/x,y}/γ_{r,⊥,⊥}|² ≤ K δ^{1/4}/α³`.

The paper notes `γ_{r,⊥,⊥} > 0` on the support of `P_{R|⊥,⊥,W_C}` (by `gamma_def_1`); off it
the summand is weighted by `0`, and Lean's `t/0 = 0` is harmless. -/
def NormsAreClose : Prop :=
  ∃ K : ℝ, 0 < K ∧ ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
      G α x₀ y₀ {n} C hG hα0 hα1 St =>
    ((Finset.univ.filter fun i : COut C => ¬ (
        (∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
          (1 - gam G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤
          K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 2) ∧
        (∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
          (1 - gamBx G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤
          K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 3))).card : ℝ) ≤
      K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) * ((n - C.card : ℕ) : ℝ)

/-- BVY `prop:local_unitaries` (line 895), constant `K`: there are unitaries `U_{i,r,x}` on
`ℂ^ι` and `V_{i,r,y}` on `ℂ^ι` with
`𝔼_I 𝔼_{R_{-i}|W_C} 𝔼_{XY∼μ} ‖(U ⊗ V) Φ̃_{r,⊥,⊥} - Φ̃_{r,x,y}‖ ≤ K δ^{1/16}/α³` (`luErr`).
The paper's "for every `i, r, x`" quantifier is the dependence of `U` on `(i, r, x)`. -/
def LocalUnitaries : Prop :=
  ∃ K : ℝ, 0 < K ∧ ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
      G α x₀ y₀ {n} C hG hα0 hα1 St =>
    ∃ (U : (i : COut C) → RR C X Y A B i → X → Matrix.unitaryGroup ι ℂ)
      (V : (i : COut C) → RR C X Y A B i → Y → Matrix.unitaryGroup ι ℂ),
      luErr G α x₀ y₀ C hG hα0 hα1 St (fun i r x => (U i r x : Matrix ι ι ℂ))
          (fun i r y => (V i r y : Matrix ι ι ℂ)) ≤
        K * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ 3

/-- BVY `lem:anchorpr_main_lemma` (line 1648). The paper's `β` depends on the constant of
`prop:local_unitaries`; we therefore quantify over that constant `K₀` and over any unitary
families meeting the `prop:local_unitaries` bound with `K₀`:
`𝔼_I ‖P_{R|W_C} P_{XY} Q_{AB|r,x,y} - P_{X_i Y_i R_{-i} A_i B_i | W_C}‖ ≤ β δ^{1/16}/α³`
(the paper writes `=`; `≤` is meant). -/
def MainLemma : Prop :=
  ∀ K₀ : ℝ, 0 < K₀ → ∃ β : ℝ, 1 ≤ β ∧ ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
      G α x₀ y₀ {n} C hG hα0 hα1 St =>
    ∀ (U : (i : COut C) → RR C X Y A B i → X → Matrix.unitaryGroup ι ℂ)
      (V : (i : COut C) → RR C X Y A B i → Y → Matrix.unitaryGroup ι ℂ),
      luErr G α x₀ y₀ C hG hα0 hα1 St (fun i r x => (U i r x : Matrix ι ι ℂ))
          (fun i r y => (V i r y : Matrix ι ι ℂ)) ≤
        K₀ * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ 3 →
      avgI C (fun i => tvDist
          (lawModel G α x₀ y₀ C hG hα0 hα1 St i (fun i r x => (U i r x : Matrix ι ι ℂ))
            (fun i r y => (V i r y : Matrix ι ι ℂ)))
          (lawFull G α x₀ y₀ C St i)) ≤
        β * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ 3

/-- BVY `prop:subset` (line 1708). `P(W) = P(W_{[n]})` and `P(W_i | W_C) = P(W_{C ∪ {i}})/P(W_C)`
are computed by `probWC` (whose question marginal is `μⁿ`, `bigP_marginal`); `log` is `log₂`.
`P(W) > 0` is an explicit hypothesis (implicit in the paper), and the conclusion also gives
`|C| < n`. The paper's proof picks a multiset `C`; its underlying set gives the statement. -/
def SubsetProp : Prop :=
  ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (ιA ιB : Type) [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) (n : ℕ),
    G.IsAnchored α x₀ y₀ → 0 < α → α < 1 →
    ∀ (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB) (ε : ℝ),
      0 < ε → ε ≤ 1 → 0 < probWC Finset.univ G α x₀ y₀ St.corr →
      16 / ε * Real.logb 2 (4 / (ε * probWC Finset.univ G α x₀ y₀ St.corr)) ≤ n →
      ∃ C : Finset (Fin n),
        (C.card : ℝ) ≤ 8 / ε * Real.logb 2 (4 / (ε * probWC Finset.univ G α x₀ y₀ St.corr)) ∧
        C.card < n ∧
        1 - ε / 2 ≤ avgI C fun i =>
          probWC (insert i.1 C) G α x₀ y₀ St.corr / probWC C G α x₀ y₀ St.corr

/-- BVY `thm:anchorpr_quantum` (line 1573), for a game anchored in the sense of Section 3
(`Game.IsAnchored`, `0 < α ≤ 1` as in the paper), with `s = answerEntropyBound A B` and the
paper's constant range `0 < c < 1/(16 log₂ e)`. -/
def AnchorPRQuantum : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 / (16 * Real.logb 2 (Real.exp 1)) ∧
    ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
      (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y), G.IsAnchored α x₀ y₀ → 0 < α → α ≤ 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (n : ℕ) (p : ℝ),
        4 / ε * Real.exp (-(c * α ^ 48 * ε ^ 17 * n) / answerEntropyBound A B) ≤ p →
        G.entReq (1 - ε) ≤ (G.pow n).entReq p

/-- `thm:anchorpr_quantum` implies the project's target statement: `H.anchor α` is anchored at
`(⊥, ⊥)` with parameter `α` (`Game.anchor_isAnchored`). -/
theorem anchoredParallelRepetition_of_anchorPRQuantum (h : AnchorPRQuantum) :
    AnchoredParallelRepetition := by
  obtain ⟨c, hc0, hc1, hc⟩ := h
  refine ⟨c, hc0, hc1, fun X Y A B _ _ _ _ H α hT hα ε hε0 hε1 n p hp => ?_⟩
  exact hc _ _ _ _ (H.anchor α) α none none (H.anchor_isAnchored α hT) hα α.2.2 ε hε0 hε1 n p hp

end BVY4

end MIPStar
