import LeanMipstar.ParRep.CondLaw
import LeanMipstar.ParRep.DepBreak

/-!
# `lem:classical_skew` for the real experiment (BVY, Sections 3.1–3.2)

Instantiates `Skew.SkewSetup` with the measure `P` of BVY (lines 604–616; `Game.bigP`) for
`n` copies of an anchored game, a set `C ⊆ [n]` and a correlation `corr` for `Gⁿ` (e.g. the
correlation `QStrategy.corr` of a strategy for `G.pow n`; it only has to satisfy
`Corr.IsProb`, which `QStrategy.corr_isProb` provides).

**Indexing.** The coordinates outside `C` are the subtype `COut C = {i : Fin n // i ∉ C}`
(the `ι` of `SkewSetup`, `m = |ι| = n - |C|`), those in `C` the subtype `CIn C`. A question
tuple `Fin n → X × Y` is glued from its two halves (`glue`, through
`Equiv.piEquivPiSubtypeProd`). Section 4 works coordinate by coordinate with `i ∉ C`, so a
subtype index carrying its proof of `i ∉ C` is the convenient form; `glue_of_mem`,
`glue_of_not_mem` convert back to `Fin n`.

**The instance.** `T₀ = (X_C, Y_C)` with `P₀ = ∏_{i ∈ C} μ` (`P0`), `V = (A_C, B_C)` with
`K = P_{A_C B_C | X Y}` the restriction of `corr` (`Kr`), `f = 𝟙[W_C]` (`fr`).

**The link.** `Fz_eq_lawFull`: the unnormalised weight of `(T₀, Ω_{-C}, Q_{-C}, V, W_C)` in
`SkewSetup` is the law `Game.lawFull` of `DepBreak.lean` (with `Ω = (T₀, Ω_{-C})` read as the
dependency-breaking variable of line 650, `oOf`), summed over the answers with the given
restriction, times `𝟙[W_C]`. `pW_eq_probWC`: `S.pW = P(W_C)`, the probability under `bigP` that
the players win every coordinate in `C`. `δ_eq`: `δ` is exactly BVY `eq:delta`,
`(1/m)(log₂(1/P(W_C)) + |C| log₂(|A||B|))`.
-/

open Real

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace SkewReal

open Skew

/-- The coordinates in `C`. -/
abbrev CIn {n : ℕ} (C : Finset (Fin n)) := {i : Fin n // i ∈ C}

/-- The coordinates outside `C` (the `ι` of `SkewSetup`). -/
abbrev COut {n : ℕ} (C : Finset (Fin n)) := {i : Fin n // i ∉ C}

section Glue

variable {n : ℕ} (C : Finset (Fin n)) {Z : Type*}

/-- Glue a tuple from its values on `C` and on the complement of `C`. -/
def glue (t : CIn C → Z) (u : COut C → Z) : Fin n → Z :=
  (Equiv.piEquivPiSubtypeProd (· ∈ C) (fun _ => Z)).symm (t, u)

theorem glue_of_mem (t : CIn C → Z) (u : COut C → Z) {i : Fin n} (hi : i ∈ C) :
    glue C t u i = t ⟨i, hi⟩ := by
  simp [glue, hi]

theorem glue_of_not_mem (t : CIn C → Z) (u : COut C → Z) {i : Fin n} (hi : i ∉ C) :
    glue C t u i = u ⟨i, hi⟩ := by
  simp [glue, hi]

theorem sum_glue [Fintype Z] (φ : (Fin n → Z) → ℝ) :
    ∑ z, φ z = ∑ t : CIn C → Z, ∑ u : COut C → Z, φ (glue C t u) := by
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ C) (fun _ => Z)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

theorem prod_split (g : Fin n → ℝ) :
    ∏ i, g i = (∏ i : CIn C, g i) * ∏ i : COut C, g i := by
  convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ C) g).symm using 3
  exact congrArg (@Finset.univ (CIn C)) (Subsingleton.elim _ _)

/-- Restrict a tuple to `C`. -/
def rIn (a : Fin n → Z) : CIn C → Z := fun i => a i

end Glue

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {n : ℕ} (C : Finset (Fin n))

/-- The `X`-questions of the tuple glued from `t` (on `C`) and `u` (off `C`). -/
def qx (t : CIn C → X × Y) (u : COut C → X × Y) : Fin n → X := fun i => (glue C t u i).1

/-- The `Y`-questions of the tuple glued from `t` (on `C`) and `u` (off `C`). -/
def qy (t : CIn C → X × Y) (u : COut C → X × Y) : Fin n → Y := fun i => (glue C t u i).2

/-- `P₀ = P_{X_C Y_C} = ∏_{i ∈ C} μ(xᵢ, yᵢ)`. -/
noncomputable def P0 (G : Game X Y A B) (t : CIn C → X × Y) : ℝ :=
  ∏ i, G.μ (t i).1 (t i).2

/-- `K = P_{A_C B_C | X Y}`: the law of the answers in `C` given all questions. -/
noncomputable def Kr (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (t : CIn C → X × Y) (u : COut C → X × Y) (v : (CIn C → A) × (CIn C → B)) : ℝ :=
  ∑ a, ∑ b, if (rIn C a, rIn C b) = v then corr (qx C t u) (qy C t u) a b else 0

/-- `f = 𝟙[W_C]` as a function of `(X_C, Y_C)` and `(A_C, B_C)`. -/
noncomputable def fr (G : Game X Y A B) (t : CIn C → X × Y)
    (v : (CIn C → A) × (CIn C → B)) : ℝ :=
  if ∀ i : CIn C, G.V (t i).1 (t i).2 (v.1 i) (v.2 i) = true then 1 else 0

/-- `𝟙[W_C]` on full tuples: the players win every coordinate in `C`. -/
noncomputable def winC (G : Game X Y A B) (x : Fin n → X) (y : Fin n → Y) (a : Fin n → A)
    (b : Fin n → B) : ℝ :=
  if ∀ i ∈ C, G.V (x i) (y i) (a i) (b i) = true then 1 else 0

/-- `P(W_C)` under the measure `P` of BVY (lines 604–616). -/
noncomputable def probWC (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y)
    (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) : ℝ :=
  ∑ ω, ∑ x, ∑ y, ∑ a, ∑ b, G.bigP α x₀ y₀ corr ω x y a b * winC C G x y a b

/-- The value of the dependency-breaking variable `Ω` (line 650) determined by `T₀ = t`
(on `C`) and `Ω_{-C} = ω`. -/
def oOf (t : CIn C → X × Y) (ω : COut C → X ⊕ Y) : Fin n → Game.DBVal X Y :=
  glue C (fun i => Sum.inr (t i)) (fun j => Sum.inl (ω j))

/-- BVY `eq:delta` (line 683) for the real experiment:
`δ = (1/m) (log₂ (1/P(W_C)) + |C| log₂ (|A||B|))`, `m = n - |C|`. -/
noncomputable def deltaC (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y)
    (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) : ℝ :=
  (1 / ((n - C.card : ℕ) : ℝ)) * (logb 2 (1 / probWC C G α x₀ y₀ corr) +
    C.card * logb 2 (Fintype.card A * Fintype.card B))

section Basic

variable {G : Game X Y A B} {corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)}

theorem P0_nonneg (t : CIn C → X × Y) : 0 ≤ P0 C G t :=
  Finset.prod_nonneg fun _ _ => G.μ_nonneg _ _

theorem sum_P0 (hG : G.total ≠ 0) : ∑ t, P0 C G t = 1 := by
  simp only [P0]
  rw [← Fintype.prod_sum (fun (_ : CIn C) (q : X × Y) => G.μ q.1 q.2)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_prod_type]; exact G.sum_μ hG

theorem Kr_nonneg (hcorr : corr.IsProb) (t u v) : 0 ≤ Kr C corr t u v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs
    · exact hcorr.nonneg _ _ _ _
    · exact le_rfl

/-- Summing the answers in `C` against a function of their restriction. -/
theorem sum_Kr_mul (t u) (g : (CIn C → A) × (CIn C → B) → ℝ) :
    ∑ v, Kr C corr t u v * g v =
      ∑ a, ∑ b, corr (qx C t u) (qy C t u) a b * g (rIn C a, rIn C b) := by
  simp only [Kr, Finset.sum_mul, ite_mul, zero_mul]
  calc ∑ v, ∑ a, ∑ b, (if (rIn C a, rIn C b) = v then
          corr (qx C t u) (qy C t u) a b * g v else 0)
        = ∑ a, ∑ v, ∑ b, (if (rIn C a, rIn C b) = v then
          corr (qx C t u) (qy C t u) a b * g v else 0) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ v, (if (rIn C a, rIn C b) = v then
          corr (qx C t u) (qy C t u) a b * g v else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_ite_eq]; simp

theorem sum_Kr (hcorr : corr.IsProb) (t u) : ∑ v, Kr C corr t u v = 1 := by
  have h := sum_Kr_mul C (corr := corr) t u (fun _ => 1)
  simp only [mul_one] at h
  rw [h, hcorr.sum_eq_one]

theorem fr_nonneg (t v) : 0 ≤ fr C G t v := by unfold fr; split_ifs <;> norm_num

theorem fr_le_one (t v) : fr C G t v ≤ 1 := by unfold fr; split_ifs <;> norm_num

theorem fr_eq_winC (t u) (a : Fin n → A) (b : Fin n → B) :
    fr C G t (rIn C a, rIn C b) = winC C G (qx C t u) (qy C t u) a b := by
  unfold fr winC
  refine if_congr ⟨fun h i hi => ?_, fun h i => ?_⟩ rfl rfl
  · have := h ⟨i, hi⟩
    simpa [qx, qy, rIn, glue_of_mem C t u hi] using this
  · have := h i.1 i.2
    simpa [qx, qy, rIn, glue_of_mem C t u i.2] using this

end Basic

section Setup

variable {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y}
  {corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)}

/-- The `SkewSetup` of the real experiment (see the module docstring). -/
noncomputable def realSetup (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (hcorr : corr.IsProb) :
    SkewSetup (COut C) (X ⊕ Y) (X × Y) (CIn C → X × Y) ((CIn C → A) × (CIn C → B)) :=
  ofGame hG hα0 hα1 (P0 C G) (Kr C corr) (fr C G) (P0_nonneg C) (sum_P0 C hG.total_ne)
    (Kr_nonneg C hcorr) (sum_Kr C hcorr) (fr_nonneg C) (fr_le_one C)

variable (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) (hcorr : corr.IsProb)

theorem realSetup_Fz (t ω u v) :
    (realSetup C hG hα0 hα1 hcorr).Fz t ω u v =
      P0 C G t * (∏ j, G.pHat α x₀ y₀ (ω j) (u j).1 (u j).2) * Kr C corr t u v *
        fr C G t v := rfl

/-- The product over the coordinates of `P̂` (resp. `μ`) factors along `C`. -/
theorem prod_coordLaw (t : CIn C → X × Y) (ω : COut C → X ⊕ Y) (u : COut C → X × Y) :
    ∏ i, G.coordLaw α x₀ y₀ C i (oOf C t ω i) (qx C t u i) (qy C t u i) =
      P0 C G t * ∏ j, G.pHat α x₀ y₀ (ω j) (u j).1 (u j).2 := by
  rw [prod_split C, P0]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [oOf, qx, qy, glue_of_mem C _ _ i.2, Game.coordLaw, i.2, true_and]
    rw [if_pos trivial]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [oOf, qx, qy, glue_of_not_mem C _ _ i.2, Game.coordLaw, i.2, if_false]

/-- **The link to the experiment.** The weight `Fz` of `SkewSetup` (the unnormalised law of
`(T₀, Ω_{-C}, Q_{-C}, V)` together with `W_C`, from which all the laws of `Skew.lean` are
defined) is the law `P_{Ω X Y A B}` of `DepBreak.lean`, at `Ω = oOf t ω`, questions glued
from `t` and `u`, summed over the answers whose restriction to `C` is `v`, times `𝟙[W_C]`. -/
theorem Fz_eq_lawFull (t ω u v) :
    (realSetup C hG hα0 hα1 hcorr).Fz t ω u v =
      ∑ a, ∑ b, if (rIn C a, rIn C b) = v then
        G.lawFull α x₀ y₀ C corr (oOf C t ω) (qx C t u) (qy C t u) a b *
          winC C G (qx C t u) (qy C t u) a b else 0 := by
  rw [realSetup_Fz]
  simp only [Game.lawFull_eq_mul, G.sum_ite_prod α x₀ y₀ C hG hα0 hα1, prod_coordLaw]
  simp only [Kr, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : (rIn C a, rIn C b) = v
  · rw [if_pos h, if_pos h, ← h, fr_eq_winC C t u]
  · simp [h]

include hG hα0 hα1 in
/-- `P(W_C) = ∑_{x,y,a,b} μⁿ(x,y) corr(x,y,a,b) 𝟙[W_C]`, by `claim:abxy`. -/
theorem probWC_eq :
    probWC C G α x₀ y₀ corr =
      ∑ x, ∑ y, ∑ a, ∑ b, (G.pow n).μ x y * corr x y a b * winC C G x y a b := by
  unfold probWC
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, Game.bigP_marginal hG hα0 hα1]

theorem sum_xy (φ : (Fin n → X) → (Fin n → Y) → ℝ) :
    ∑ x, ∑ y, φ x y = ∑ q : Fin n → X × Y, φ (fun i => (q i).1) (fun i => (q i).2) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

theorem prod_μ_glue (t : CIn C → X × Y) (u : COut C → X × Y) :
    ∏ i, G.μ (qx C t u i) (qy C t u i) = P0 C G t * ∏ j, G.μ (u j).1 (u j).2 := by
  rw [prod_split C, P0]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp only [qx, qy, glue_of_mem C _ _ i.2]
  · exact Finset.prod_congr rfl fun i _ => by simp only [qx, qy, glue_of_not_mem C _ _ i.2]

include hG hα0 hα1 in
theorem sum_prod_pHat (u : COut C → X × Y) :
    ∑ ω : COut C → X ⊕ Y, ∏ j, G.pHat α x₀ y₀ (ω j) (u j).1 (u j).2 =
      ∏ j, G.μ (u j).1 (u j).2 := by
  rw [← Fintype.prod_sum (fun j (o : X ⊕ Y) => G.pHat α x₀ y₀ o (u j).1 (u j).2)]
  exact Finset.prod_congr rfl fun j _ => hG.pHat_marginal hα0 hα1 _ _

/-- **`S.pW = P(W_C)`**: the `P(W_C)` of `SkewSetup` is the probability, under the measure
`P` of BVY, that the players win every coordinate in `C`. -/
theorem pW_eq_probWC :
    (realSetup C hG hα0 hα1 hcorr).pW = probWC C G α x₀ y₀ corr := by
  rw [SkewSetup.pW_eq, probWC_eq C hG hα0 hα1]
  simp only [realSetup_Fz]
  have hL : ∀ t, ∑ ω : COut C → X ⊕ Y, ∑ u : COut C → X × Y, ∑ v,
      P0 C G t * (∏ j, G.pHat α x₀ y₀ (ω j) (u j).1 (u j).2) * Kr C corr t u v * fr C G t v =
      ∑ u : COut C → X × Y, P0 C G t * (∏ j, G.μ (u j).1 (u j).2) *
        ∑ v, Kr C corr t u v * fr C G t v := by
    intro t
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← sum_prod_pHat C hG hα0 hα1 u]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ω _ => ?_
    ring
  have hR : ∀ x y, ∑ a, ∑ b, (G.pow n).μ x y * corr x y a b * winC C G x y a b =
      (G.pow n).μ x y * ∑ a, ∑ b, corr x y a b * winC C G x y a b := by
    intro x y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [hL, hR]
  rw [sum_xy (fun x y => (G.pow n).μ x y * ∑ a, ∑ b, corr x y a b * winC C G x y a b),
    sum_glue C]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  rw [sum_Kr_mul C t u (fr C G t), Game.μ_pow]
  change _ = (∏ i, G.μ (qx C t u i) (qy C t u i)) *
    ∑ a, ∑ b, corr (qx C t u) (qy C t u) a b * winC C G (qx C t u) (qy C t u) a b
  rw [prod_μ_glue C]
  simp only [fr_eq_winC C t u]

omit hG hα0 hα1 hcorr in
theorem card_COut : Fintype.card (COut C) = n - C.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

omit hG hα0 hα1 hcorr in
/-- `|𝒱| = (|A||B|)^{|C|}` for `𝒱 = A^C × B^C`. -/
theorem card_V :
    Fintype.card ((CIn C → A) × (CIn C → B)) = (Fintype.card A * Fintype.card B) ^ C.card := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, mul_pow]

/-- The `δ` of `SkewSetup` is BVY `eq:delta` for the real experiment. -/
theorem delta_eq : (realSetup C hG hα0 hα1 hcorr).δ = deltaC C G α x₀ y₀ corr := by
  rw [SkewSetup.δ, deltaC, card_COut, card_V, pW_eq_probWC C hG hα0 hα1 hcorr, Nat.cast_pow,
    Real.logb_pow, Nat.cast_mul]

omit hG hα0 hα1 hcorr in
theorem nonempty_COut (hm : C.card < n) : Nonempty (COut C) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : Fintype.card (COut C) = 0 := Fintype.card_eq_zero
  rw [card_COut] at h0
  omega

/-- BVY `lem:classical_skew`, item 1 (line 692), for the real experiment:
`𝔼_{i ∉ C} ‖P_{ΩᵢXᵢYᵢ | W_C} - P_{ΩᵢXᵢYᵢ}‖ ≤ √δ`, `m = n - |C| > 0`, `P(W_C) > 0`. -/
theorem real_skew_1 (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ corr) :
    (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, tvDist ((realSetup C hG hα0 hα1 hcorr).lawOQ i)
      (realSetup C hG hα0 hα1 hcorr).νOQ ≤ √(deltaC C G α x₀ y₀ corr) := by
  haveI := nonempty_COut C hm
  rw [← pW_eq_probWC C hG hα0 hα1 hcorr] at hW
  have h := SkewSetup.classical_skew_1 hW
  rwa [card_COut, delta_eq] at h

/-- BVY `lem:classical_skew`, item 2 (line 693), for the real experiment:
`𝔼_{i ∉ C} ‖P_{ΩᵢXᵢYᵢR_{-i} | W_C} - P_{Ωᵢ|W_C} P_{XᵢYᵢ|Ωᵢ} P_{R_{-i}|Ωᵢ,W_C}‖ ≤ √δ`. -/
theorem real_skew_2 (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ corr) :
    (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, tvDist ((realSetup C hG hα0 hα1 hcorr).lawOQR i)
      ((realSetup C hG hα0 hα1 hcorr).lawB i) ≤ √(deltaC C G α x₀ y₀ corr) := by
  haveI := nonempty_COut C hm
  rw [← pW_eq_probWC C hG hα0 hα1 hcorr] at hW
  have h := SkewSetup.classical_skew_2 hW
  rwa [card_COut, delta_eq] at h

/-- BVY `lem:classical_skew`, item 3 (line 694), for the real experiment, `K = 6`:
`𝔼_{i ∉ C} ‖P_{Ωᵢ|W_C} P_{R_{-i}|XᵢYᵢ=(⊥,⊥),W_C} - P_{Ωᵢ|W_C} P_{R_{-i}|Ωᵢ,W_C}‖
≤ 6√δ/α²`. -/
theorem real_skew_3 (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ corr) :
    (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, tvDist
      (jointOf ((realSetup C hG hα0 hα1 hcorr).lawO i)
        fun _ => (realSetup C hG hα0 hα1 hcorr).condRQ i (x₀, y₀))
      (jointOf ((realSetup C hG hα0 hα1 hcorr).lawO i)
        ((realSetup C hG hα0 hα1 hcorr).condRO i)) ≤
      6 * √(deltaC C G α x₀ y₀ corr) / α ^ 2 := by
  haveI := nonempty_COut C hm
  rw [← pW_eq_probWC C hG hα0 hα1 hcorr] at hW
  have h : (1 / (Fintype.card (COut C) : ℝ)) * ∑ i, tvDist
      (jointOf ((realSetup C hG hα0 hα1 hcorr).lawO i)
        fun _ => (realSetup C hG hα0 hα1 hcorr).condRQ i (x₀, y₀))
      (jointOf ((realSetup C hG hα0 hα1 hcorr).lawO i)
        ((realSetup C hG hα0 hα1 hcorr).condRO i)) ≤
      6 * √(realSetup C hG hα0 hα1 hcorr).δ / α ^ 2 :=
    classical_skew_3_anchored hG hα0 hα1 _ _ _ _ _ _ _ _ _ hW
  rwa [card_COut, delta_eq] at h

/-- BVY `lem:classical_skew`, item 4 (line 695), for the real experiment, `K = 13`:
`𝔼_{i ∉ C} ‖P_{XᵢYᵢ} P_{R_{-i}|XᵢYᵢ=(⊥,⊥),W_C} - P_{XᵢYᵢ} P_{R_{-i}|XᵢYᵢ,W_C}‖ ≤ 13√δ/α²`
(`P_{XᵢYᵢ} = μ`, `pHat_marginal`). -/
theorem real_skew_4 (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ corr) :
    (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, tvDist
      (jointOf (realSetup C hG hα0 hα1 hcorr).νQ
        fun _ => (realSetup C hG hα0 hα1 hcorr).condRQ i (x₀, y₀))
      (jointOf (realSetup C hG hα0 hα1 hcorr).νQ ((realSetup C hG hα0 hα1 hcorr).condRQ i)) ≤
      13 * √(deltaC C G α x₀ y₀ corr) / α ^ 2 := by
  haveI := nonempty_COut C hm
  rw [← pW_eq_probWC C hG hα0 hα1 hcorr] at hW
  have h : (1 / (Fintype.card (COut C) : ℝ)) * ∑ i, tvDist
      (jointOf (realSetup C hG hα0 hα1 hcorr).νQ
        fun _ => (realSetup C hG hα0 hα1 hcorr).condRQ i (x₀, y₀))
      (jointOf (realSetup C hG hα0 hα1 hcorr).νQ ((realSetup C hG hα0 hα1 hcorr).condRQ i)) ≤
      13 * √(realSetup C hG hα0 hα1 hcorr).δ / α ^ 2 :=
    classical_skew_4_anchored hG hα0 hα1 _ _ _ _ _ _ _ _ _ hW
  rwa [card_COut, delta_eq] at h

/-- `P_{XᵢYᵢ} = μ` in the real experiment. -/
theorem realSetup_νQ (q : X × Y) : (realSetup C hG hα0 hα1 hcorr).νQ q = G.μ q.1 q.2 :=
  hG.pHat_marginal hα0 hα1 q.1 q.2

end Setup

end SkewReal

end MIPStar
