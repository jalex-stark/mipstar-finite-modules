import LeanMipstar.ParRep.SkewReal
import LeanMipstar.ParRep.StatesG

/-!
# `prop:gamma` for the real experiment (BVY, lines 860–886)

Fix `n` copies of an anchored game, `C ⊆ [n]`, a coordinate `i`, a value `o` of the
dependency-breaking variable `Ω` (only `o_{-i}` is used) and a strategy `St` for `Gⁿ`.

* `jointH h v`: the unnormalised probability, under `P = Game.bigP` with `corr = St.corr`, of
  `Ω_{-i} = o_{-i}`, `(A_C, B_C) = v`, weighted by an event `h(Ω_i, X_i, Y_i)` on coordinate `i`;
  `condH h v = jointH h v / ∑_v' jointH h v'` is the conditional law of `(A_C, B_C)`.
  `hXY s y` is the event `X_i = s, Y_i = y`; `hMY m y` the event `Ω_i = (A, m), Y_i = y`.
* `pX s`, `qY y`: the laws `P_{X | Ω_{-i} = o_{-i}, X_i = s}` and `P_{Y | Ω_{-i} = o_{-i}, Y_i = y}`
  of `eq:states-operators-2`, written in their closed product form: `X_C = o_C`,
  `X_j ∼ P̂_{X | Ω_j = o_j}` for `j ∉ C ∪ {i}` independently, `X_i = s` (normalised by their sum).

Results: `gamma_def_1` (`eq:gamma-def-1`, `γ_{s,y}² = P(A_C B_C | Ω_{-i}, X_i = s, Y_i = y)`) and
`gamma_def_3` (`eq:gamma-def-3`, `γ_{⊥/m,y}² = P(A_C B_C | Ω_{-i}, Ω_i = (A, m), Y_i = y)`).
The paper's proof uses the conditional independence of `X` and `Y` given
`(Ω_{-i}, X_i, Y_i)`; here it is the factorisation `jointH_eq` of the joint weight into
`cF · uF(x) · wF(y)`.
-/

open scoped Kronecker ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace GammaReal

open SkewReal BVYStates

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))
  (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
  (i : Fin n) (o : Fin n → Game.DBVal X Y)

/-- The law of `(A_C, B_C)` given the questions: `∑_{a, b | a_C, b_C = v} corr x y a b`. -/
noncomputable def margC (x : Fin n → X) (y : Fin n → Y) (v : (CIn C → A) × (CIn C → B)) : ℝ :=
  ∑ a, ∑ b, if (rIn C a, rIn C b) = v then corr x y a b else 0

/-- The weight under `P` of `Ω_{-i} = o_{-i}` and `(A_C, B_C) = v`, with coordinate `i`
weighted by `h(Ω_i, X_i, Y_i)` (an indicator for the events of `prop:gamma`). -/
noncomputable def jointH (h : X ⊕ Y → X → Y → ℝ) (v : (CIn C → A) × (CIn C → B)) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, if (rIn C a, rIn C b) = v then
    (∑ ω, if (∀ j, j ≠ i → Game.omegaOf C ω x y j = o j) then
      h (ω i) (x i) (y i) * G.bigP α x₀ y₀ corr ω x y a b else 0) else 0

/-- The conditional law of `(A_C, B_C)` given `Ω_{-i} = o_{-i}` and the event `h`. -/
noncomputable def condH (h : X ⊕ Y → X → Y → ℝ) (v : (CIn C → A) × (CIn C → B)) : ℝ :=
  jointH G α x₀ y₀ C corr i o h v / ∑ v', jointH G α x₀ y₀ C corr i o h v'

/-- The event `X_i = s, Y_i = y₁`. -/
def hXY (s : X) (y₁ : Y) : X ⊕ Y → X → Y → ℝ := fun _ x y => if x = s ∧ y = y₁ then 1 else 0

/-- The event `Ω_i = (A, m), Y_i = y₁`. -/
def hMY (m : X) (y₁ : Y) : X ⊕ Y → X → Y → ℝ :=
  fun w _ y => if w = Sum.inl m ∧ y = y₁ then 1 else 0

/-- The constant factor of coordinate `j ≠ i`. -/
noncomputable def cW (j : Fin n) : ℝ :=
  match o j with
  | Sum.inl w => if j ∈ C then 0 else G.pDM α x₀ y₀ w
  | Sum.inr p => if j ∈ C then G.μ p.1 p.2 else 0

/-- The `X`-factor of coordinate `j ≠ i`: `P̂_{X | Ω_j = o_j}` (or `𝟙[x = o_j.1]` for `j ∈ C`). -/
noncomputable def aW (j : Fin n) (x : X) : ℝ :=
  match o j with
  | Sum.inl w => G.pXgivenDM α x₀ w x
  | Sum.inr p => if x = p.1 then 1 else 0

/-- The `Y`-factor of coordinate `j ≠ i`. -/
noncomputable def bW (j : Fin n) (y : Y) : ℝ :=
  match o j with
  | Sum.inl w => G.pYgivenDM α y₀ w y
  | Sum.inr p => if y = p.2 then 1 else 0

/-- The `X`-weight `φ(x_i) ∏_{j ≠ i} aW_j(x_j)`. -/
noncomputable def uF (φ : X → ℝ) (x : Fin n → X) : ℝ :=
  ∏ j, if j = i then φ (x j) else aW G α x₀ o j (x j)

/-- The `Y`-weight `ψ(y_i) ∏_{j ≠ i} bW_j(y_j)`. -/
noncomputable def wF (ψ : Y → ℝ) (y : Fin n → Y) : ℝ :=
  ∏ j, if j = i then ψ (y j) else bW G α y₀ o j (y j)

/-- The constant `c ∏_{j ≠ i} cW_j`. -/
noncomputable def cF (c : ℝ) : ℝ :=
  ∏ j, if j = i then c else cW G α x₀ y₀ C o j

/-- BVY `eq:states-operators-2`: `P_{X | Ω_{-i} = o_{-i}, X_i = s}` in closed form. -/
noncomputable def pX (s : X) (x : Fin n → X) : ℝ :=
  uF G α x₀ i o (fun z => if z = s then 1 else 0) x /
    ∑ x', uF G α x₀ i o (fun z => if z = s then 1 else 0) x'

/-- BVY `eq:states-operators-2`: `P_{Y | Ω_{-i} = o_{-i}, Y_i = y₁}` in closed form. -/
noncomputable def qY (y₁ : Y) (y : Fin n → Y) : ℝ :=
  wF G α y₀ i o (fun z => if z = y₁ then 1 else 0) y /
    ∑ y', wF G α y₀ i o (fun z => if z = y₁ then 1 else 0) y'

/-! ### Factorisation -/

theorem prod_ite_eq_mul {M : Type*} [CommMonoid M] (t : M) (f : Fin n → M) :
    ∏ j, (if j = i then t else f j) = t * ∏ j, (if j = i then 1 else f j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => if j = i then 1 else f j) (Finset.mem_univ i),
    if_pos rfl, if_pos rfl, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj), if_neg (Finset.ne_of_mem_erase hj)]

theorem uF_eq_mul (φ : X → ℝ) (x : Fin n → X) :
    uF G α x₀ i o φ x = φ (x i) * uF G α x₀ i o (fun _ => 1) x := by
  rw [uF, uF, ← prod_ite_eq_mul i (φ (x i))]
  · refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h; rfl
    · rfl

theorem sum_uF (φ : X → ℝ) :
    ∑ x, uF G α x₀ i o φ x = (∑ z, φ z) * ∏ j, (if j = i then 1 else ∑ z, aW G α x₀ o j z) := by
  rw [← prod_ite_eq_mul]
  have h : ∀ j, (if j = i then ∑ z, φ z else ∑ z, aW G α x₀ o j z) =
      ∑ z, (if j = i then φ z else aW G α x₀ o j z) := fun j => by split_ifs <;> rfl
  simp only [h, Fintype.prod_sum]
  rfl

theorem sum_wF (ψ : Y → ℝ) :
    ∑ y, wF G α y₀ i o ψ y = (∑ z, ψ z) * ∏ j, (if j = i then 1 else ∑ z, bW G α y₀ o j z) := by
  rw [← prod_ite_eq_mul]
  have h : ∀ j, (if j = i then ∑ z, ψ z else ∑ z, bW G α y₀ o j z) =
      ∑ z, (if j = i then ψ z else bW G α y₀ o j z) := fun j => by split_ifs <;> rfl
  simp only [h, Fintype.prod_sum]
  rfl

variable {G α x₀ y₀}

/-- One coordinate `j ≠ i` of `∑_ω 𝟙[Ω_j = o_j] P̂`. -/
theorem coord_factor (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (j : Fin n)
    (x : X) (y : Y) :
    (∑ w, if (if j ∈ C then (Sum.inr (x, y) : Game.DBVal X Y) else Sum.inl w) = o j then
      G.pHat α x₀ y₀ w x y else 0) = cW G α x₀ y₀ C o j * aW G α x₀ o j x * bW G α y₀ o j y := by
  unfold cW aW bW
  rcases o j with w₀ | p <;> by_cases hj : j ∈ C
  · simp [hj]
  · simp only [hj, if_false, Sum.inl.injEq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact G.pHat_eq α x₀ y₀ w₀ x y
  · simp only [hj, if_true, Sum.inr.injEq]
    by_cases hx : x = p.1 <;> by_cases hy : y = p.2
    · subst hx hy
      simp only [if_true, mul_one]
      exact hG.pHat_marginal hα0 hα1 _ _
    all_goals simp [Prod.ext_iff, hx, hy]
  · simp [hj]

/-- The weight of `(X, Y) = (x, y)` together with `Ω_{-i} = o_{-i}` and the event `h`, as a
product `cF · uF(x) · wF(y)` (conditional independence of `X` and `Y`). -/
theorem sum_omega_eq (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (h : X ⊕ Y → X → Y → ℝ) (c : ℝ) (φ : X → ℝ) (ψ : Y → ℝ)
    (hfac : ∀ x y, ∑ w, h w x y * G.pHat α x₀ y₀ w x y = c * φ x * ψ y)
    (x : Fin n → X) (y : Fin n → Y) :
    (∑ ω, if (∀ j, j ≠ i → Game.omegaOf C ω x y j = o j) then
      h (ω i) (x i) (y i) * ∏ j, G.pHat α x₀ y₀ (ω j) (x j) (y j) else 0) =
      cF G α x₀ y₀ C i o c * uF G α x₀ i o φ x * wF G α y₀ i o ψ y := by
  set f : Fin n → X ⊕ Y → ℝ := fun j w =>
    if j = i then h w (x i) (y i) * G.pHat α x₀ y₀ w (x j) (y j)
    else if (if j ∈ C then (Sum.inr (x j, y j) : Game.DBVal X Y) else Sum.inl w) = o j then
      G.pHat α x₀ y₀ w (x j) (y j) else 0 with hf
  have h1 : ∀ ω : Fin n → X ⊕ Y, (if (∀ j, j ≠ i → Game.omegaOf C ω x y j = o j) then
      h (ω i) (x i) (y i) * ∏ j, G.pHat α x₀ y₀ (ω j) (x j) (y j) else 0) = ∏ j, f j (ω j) := by
    intro ω
    by_cases hE : ∀ j, j ≠ i → Game.omegaOf C ω x y j = o j
    · rw [if_pos hE]
      have : ∀ j, f j (ω j) =
          (if j = i then h (ω i) (x i) (y i) else 1) * G.pHat α x₀ y₀ (ω j) (x j) (y j) := by
        intro j
        simp only [hf]
        by_cases hji : j = i
        · subst hji; simp
        · rw [if_neg hji, if_neg hji, one_mul]
          exact if_pos (hE j hji)
      simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    · rw [if_neg hE]
      push_neg at hE
      obtain ⟨j, hji, hne⟩ := hE
      refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
      simp only [hf, if_neg hji]
      exact if_neg hne
  simp only [h1]
  rw [← Fintype.prod_sum, cF, uF, wF, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    simp only [hf, if_true]
    exact hfac _ _
  · simp only [hf, if_neg hji]
    exact coord_factor C o hG hα0 hα1 j (x j) (y j)

/-- `jointH = cF · ∑_{x, y} uF(x) wF(y) P(A_C B_C = v | x, y)`. -/
theorem jointH_eq (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (h : X ⊕ Y → X → Y → ℝ) (c : ℝ) (φ : X → ℝ) (ψ : Y → ℝ)
    (hfac : ∀ x y, ∑ w, h w x y * G.pHat α x₀ y₀ w x y = c * φ x * ψ y)
    (v : (CIn C → A) × (CIn C → B)) :
    jointH G α x₀ y₀ C corr i o h v = cF G α x₀ y₀ C i o c *
      ∑ x, ∑ y, uF G α x₀ i o φ x * wF G α y₀ i o ψ y * margC C corr x y v := by
  have hin : ∀ x y a b, (∑ ω, if (∀ j, j ≠ i → Game.omegaOf C ω x y j = o j) then
      h (ω i) (x i) (y i) * G.bigP α x₀ y₀ corr ω x y a b else 0) =
      cF G α x₀ y₀ C i o c * uF G α x₀ i o φ x * wF G α y₀ i o ψ y * corr x y a b := by
    intro x y a b
    rw [← sum_omega_eq C i o hG hα0 hα1 h c φ ψ hfac, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold Game.bigP
    split_ifs <;> ring
  simp only [jointH, hin, margC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

omit [DecidableEq X] [DecidableEq Y] in
theorem sum_margC (hcorr : corr.IsProb) (x : Fin n → X) (y : Fin n → Y) :
    ∑ v, margC C corr x y v = 1 := by
  simp only [margC]
  rw [Finset.sum_comm]
  rw [← hcorr.sum_eq_one x y]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The conditional law of `(A_C, B_C)`: `E_{X ∼ uF/∑uF} E_{Y ∼ wF/∑wF} P(A_C B_C = v | X, Y)`. -/
theorem condH_eq (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hcorr : corr.IsProb) (h : X ⊕ Y → X → Y → ℝ) (c : ℝ) (φ : X → ℝ) (ψ : Y → ℝ)
    (hfac : ∀ x y, ∑ w, h w x y * G.pHat α x₀ y₀ w x y = c * φ x * ψ y)
    (htot : ∑ v, jointH G α x₀ y₀ C corr i o h v ≠ 0)
    (v : (CIn C → A) × (CIn C → B)) :
    condH G α x₀ y₀ C corr i o h v = ∑ x, ∑ y,
      (uF G α x₀ i o φ x / ∑ x', uF G α x₀ i o φ x') *
      (wF G α y₀ i o ψ y / ∑ y', wF G α y₀ i o ψ y') * margC C corr x y v := by
  have hT : ∑ v, jointH G α x₀ y₀ C corr i o h v = cF G α x₀ y₀ C i o c *
      ((∑ x, uF G α x₀ i o φ x) * ∑ y, wF G α y₀ i o ψ y) := by
    simp only [jointH_eq C corr i o hG hα0 hα1 h c φ ψ hfac, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, sum_margC C corr hcorr, mul_one]
  rw [hT] at htot
  have hc : cF G α x₀ y₀ C i o c ≠ 0 := left_ne_zero_of_mul htot
  have hU : ∑ x, uF G α x₀ i o φ x ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul htot)
  have hW : ∑ y, wF G α y₀ i o ψ y ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul htot)
  rw [condH, hT, jointH_eq C corr i o hG hα0 hα1 h c φ ψ hfac, mul_div_mul_left _ _ hc,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  field_simp

/-! ### `γ²` as an average of correlations -/

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem margOp_eq_avgOp {Ans Z : Type*} [Fintype Ans] [DecidableEq Z] (π : Ans → Z)
    (E : Ans → Matrix ιA ιA ℂ) (z : Z) :
    margOp π E z = avgOp (fun a => if π a = z then 1 else 0) E := by
  rw [margOp, avgOp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem margOp_posSemidef {Ans Z : Type*} [Fintype Ans] [DecidableEq Z] (π : Ans → Z)
    (E : Ans → Matrix ιA ιA ℂ) (hE : ∀ a, (E a).PosSemidef) (z : Z) :
    (margOp π E z).PosSemidef :=
  Matrix.posSemidef_sum _ fun a _ => hE a

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem avgOp_posSemidef {Ξ : Type*} [Fintype Ξ] (p : Ξ → ℝ) (hp : ∀ ξ, 0 ≤ p ξ)
    (F : Ξ → Matrix ιA ιA ℂ) (hF : ∀ ξ, (F ξ).PosSemidef) : (avgOp p F).PosSemidef :=
  Matrix.posSemidef_sum _ fun ξ _ => (hF ξ).smul (by exact_mod_cast hp ξ)

omit [DecidableEq X] [DecidableEq Y] in
/-- `⟨ψ| A_x(a_C) ⊗ B_y(b_C) |ψ⟩ = P(A_C B_C = v | x, y)` (`claim:abxy`). -/
theorem expect_margOp (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (x : Fin n → X) (y : Fin n → Y) (v : (CIn C → A) × (CIn C → B)) :
    expect St.ψ (margOp (rIn C) (St.alice x).E v.1 ⊗ₖ margOp (rIn C) (St.bob y).E v.2) =
      margC C St.corr x y v := by
  rw [margOp_eq_avgOp, margOp_eq_avgOp, expect_avgOp, margC]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have he : expect St.ψ ((St.alice x).E a ⊗ₖ (St.bob y).E b) = St.corr x y a b := rfl
  rw [he]
  by_cases h1 : rIn C a = v.1 <;> by_cases h2 : rIn C b = v.2 <;>
    simp [h1, h2, Prod.ext_iff]

omit [DecidableEq X] [DecidableEq Y] in
/-- `γ² = E_{X ∼ p} E_{Y ∼ q} P(A_C B_C = v | X, Y)` for the averaged operators. -/
theorem gamma_sq_eq (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (p : (Fin n → X) → ℝ) (q : (Fin n → Y) → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (v : (CIn C → A) × (CIn C → B)) :
    gammaN (avgOp p fun x => margOp (rIn C) (St.alice x).E v.1)
      (avgOp q fun y => margOp (rIn C) (St.bob y).E v.2) St.ψ ^ 2 =
      ∑ x, ∑ y, p x * q y * margC C St.corr x y v := by
  rw [gammaN_sq (avgOp_posSemidef _ hp _ fun x => margOp_posSemidef _ _
      (St.alice x).posSemidef _)
    (avgOp_posSemidef _ hq _ fun y => margOp_posSemidef _ _ (St.bob y).posSemidef _),
    expect_avgOp]
  simp only [expect_margOp]

/-! ### Nonnegativity -/

theorem aW_nonneg (hα0 : 0 < α) (hα1 : α < 1) (j : Fin n) (x : X) : 0 ≤ aW G α x₀ o j x := by
  unfold aW
  rcases o j with w | p
  · rcases w with m | m
    · simp only [Game.pXgivenDM, Game.noisy, Game.eta]
      split_ifs <;> linarith
    · exact div_nonneg (G.μ_nonneg _ _) (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _)
  · dsimp only; split_ifs <;> norm_num

theorem bW_nonneg (hα0 : 0 < α) (hα1 : α < 1) (j : Fin n) (y : Y) : 0 ≤ bW G α y₀ o j y := by
  unfold bW
  rcases o j with w | p
  · rcases w with m | m
    · exact div_nonneg (G.μ_nonneg _ _) (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _)
    · simp only [Game.pYgivenDM, Game.noisy, Game.eta]
      split_ifs <;> linarith
  · dsimp only; split_ifs <;> norm_num

theorem pX_nonneg (hα0 : 0 < α) (hα1 : α < 1) (s : X) (x : Fin n → X) :
    0 ≤ pX G α x₀ i o s x := by
  have hu : ∀ x, 0 ≤ uF G α x₀ i o (fun z => if z = s then 1 else 0) x := fun x =>
    Finset.prod_nonneg fun j _ => by
      split_ifs
      · dsimp only; split_ifs <;> norm_num
      · exact aW_nonneg o hα0 hα1 j _
  exact div_nonneg (hu x) (Finset.sum_nonneg fun x _ => hu x)

theorem qY_nonneg (hα0 : 0 < α) (hα1 : α < 1) (y₁ : Y) (y : Fin n → Y) :
    0 ≤ qY G α y₀ i o y₁ y := by
  have hu : ∀ y, 0 ≤ wF G α y₀ i o (fun z => if z = y₁ then 1 else 0) y := fun y =>
    Finset.prod_nonneg fun j _ => by
      split_ifs
      · dsimp only; split_ifs <;> norm_num
      · exact bW_nonneg o hα0 hα1 j _
  exact div_nonneg (hu y) (Finset.sum_nonneg fun y _ => hu y)

/-! ### `prop:gamma` -/

theorem hfac_XY (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (s : X) (y₁ : Y)
    (x : X) (y : Y) :
    ∑ w, hXY s y₁ w x y * G.pHat α x₀ y₀ w x y =
      G.μ s y₁ * (if x = s then 1 else 0) * (if y = y₁ then 1 else 0) := by
  by_cases hx : x = s <;> by_cases hy : y = y₁
  · subst hx hy
    simp only [hXY, and_self, if_true, one_mul, mul_one]
    exact hG.pHat_marginal hα0 hα1 _ _
  all_goals simp [hXY, hx, hy]

theorem hfac_MY (m : X) (y₁ : Y) (x : X) (y : Y) :
    ∑ w, hMY m y₁ w x y * G.pHat α x₀ y₀ w x y =
      (1 / 2 * G.pMA α x₀ m * G.condYX m y₁) * Game.noisy α x₀ m x *
        (if y = y₁ then 1 else 0) := by
  by_cases hy : y = y₁
  · subst hy
    simp only [hMY, and_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Game.pHat]
    ring
  · simp [hMY, hy]

/-- BVY `prop:gamma`, `eq:gamma-def-1` (line 864), for the real experiment: with
`A_s(a_C) = E_{X ∼ P_{X | Ω_{-i}, X_i = s}} A_X(a_C)` and
`B_y(b_C) = E_{Y ∼ P_{Y | Ω_{-i}, Y_i = y}} B_Y(b_C)` (`eq:states-operators-1/2`),
`γ_{s,y}² = P(A_C B_C = (a_C, b_C) | Ω_{-i} = o_{-i}, X_i = s, Y_i = y)`.
The hypothesis `htot` says the conditioning event has positive probability. -/
theorem gamma_def_1 (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB) (s : X) (y₁ : Y)
    (htot : ∑ v, jointH G α x₀ y₀ C St.corr i o (hXY s y₁) v ≠ 0)
    (v : (CIn C → A) × (CIn C → B)) :
    gammaN (avgOp (pX G α x₀ i o s) fun x => margOp (rIn C) (St.alice x).E v.1)
      (avgOp (qY G α y₀ i o y₁) fun y => margOp (rIn C) (St.bob y).E v.2) St.ψ ^ 2 =
      condH G α x₀ y₀ C St.corr i o (hXY s y₁) v := by
  rw [gamma_sq_eq C St _ _ (pX_nonneg i o hα0 hα1 s) (qY_nonneg i o hα0 hα1 y₁),
    condH_eq C St.corr i o hG hα0 hα1 St.corr_isProb _ _ _ _ (hfac_XY hG hα0 hα1 s y₁) htot]
  rfl

/-- BVY `prop:gamma`, `eq:gamma-def-3` (line 868), for the real experiment: with
`A_{⊥/m} = η A_⊥ + (1 - η) A_m` (`eq:states-operators-3`, `⊥ = x₀`),
`γ_{⊥/m,y}² = P(A_C B_C = (a_C, b_C) | Ω_{-i} = o_{-i}, Ω_i = (A, m), Y_i = y)`. -/
theorem gamma_def_3 (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB) (m : X) (y₁ : Y)
    (htot : ∑ v, jointH G α x₀ y₀ C St.corr i o (hMY m y₁) v ≠ 0)
    (v : (CIn C → A) × (CIn C → B)) :
    gammaN (mixOp (Game.eta α)
        (avgOp (pX G α x₀ i o x₀) fun x => margOp (rIn C) (St.alice x).E v.1)
        (avgOp (pX G α x₀ i o m) fun x => margOp (rIn C) (St.alice x).E v.1))
      (avgOp (qY G α y₀ i o y₁) fun y => margOp (rIn C) (St.bob y).E v.2) St.ψ ^ 2 =
      condH G α x₀ y₀ C St.corr i o (hMY m y₁) v := by
  have hη0 : 0 ≤ Game.eta α := by unfold Game.eta; linarith
  have hη1 : Game.eta α ≤ 1 := by unfold Game.eta; linarith
  have hA : ∀ s, (avgOp (pX G α x₀ i o s) fun x =>
      margOp (rIn C) (St.alice x).E v.1).PosSemidef := fun s =>
    avgOp_posSemidef _ (pX_nonneg i o hα0 hα1 s) _ fun x =>
      margOp_posSemidef _ _ (St.alice x).posSemidef _
  have hB : (avgOp (qY G α y₀ i o y₁) fun y =>
      margOp (rIn C) (St.bob y).E v.2).PosSemidef :=
    avgOp_posSemidef _ (qY_nonneg i o hα0 hα1 y₁) _ fun y =>
      margOp_posSemidef _ _ (St.bob y).posSemidef _
  rw [gammaN_mix_sq hη0 hη1 (hA x₀) (hA m) hB, gammaN_sq (hA x₀) hB, gammaN_sq (hA m) hB,
    ← gammaN_sq (hA x₀) hB, ← gammaN_sq (hA m) hB,
    gamma_sq_eq C St _ _ (pX_nonneg i o hα0 hα1 x₀) (qY_nonneg i o hα0 hα1 y₁),
    gamma_sq_eq C St _ _ (pX_nonneg i o hα0 hα1 m) (qY_nonneg i o hα0 hα1 y₁),
    condH_eq C St.corr i o hG hα0 hα1 St.corr_isProb _ _ _ _ (hfac_MY m y₁) htot]
  -- the noisy weight is the `η`-mixture of the two point weights, with the same normaliser
  have hsum : ∀ φ : X → ℝ, ∑ z, φ z = 1 → ∑ x, uF G α x₀ i o φ x =
      ∏ j, (if j = i then 1 else ∑ z, aW G α x₀ o j z) := fun φ hφ => by
    rw [sum_uF, hφ, one_mul]
  have hpt : ∀ s : X, ∑ z : X, (if z = s then (1 : ℝ) else 0) = 1 := fun s => by simp
  have hmix : ∀ x, uF G α x₀ i o (Game.noisy α x₀ m) x / ∑ x', uF G α x₀ i o
      (Game.noisy α x₀ m) x' =
      Game.eta α * pX G α x₀ i o x₀ x + (1 - Game.eta α) * pX G α x₀ i o m x := by
    intro x
    rw [pX, pX, hsum _ (Game.sum_noisy α x₀ m), hsum _ (hpt x₀), hsum _ (hpt m),
      uF_eq_mul, uF_eq_mul G α x₀ i o (fun z => if z = x₀ then 1 else 0),
      uF_eq_mul G α x₀ i o (fun z => if z = m then 1 else 0)]
    simp only [Game.noisy]
    split_ifs <;> ring
  simp only [hmix]
  rw [show qY G α y₀ i o y₁ = fun y => wF G α y₀ i o (fun z => if z = y₁ then 1 else 0) y /
    ∑ y', wF G α y₀ i o (fun z => if z = y₁ then 1 else 0) y' from rfl]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_ <;> ring

end GammaReal

end MIPStar
