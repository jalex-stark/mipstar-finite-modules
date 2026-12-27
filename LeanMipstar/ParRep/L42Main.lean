import LeanMipstar.ParRep.L42Uhlmann
import LeanMipstar.ParRep.Subset

/-!
# BVY `lem:unitary_bounds` (anchoring paper, line 1069): the final steps

The proof of `lem:unitary_bounds` (lines 1080–1319) has two parts.

1. The quantum-information part: the claims `claim:xi-change-x` (line 1115),
   `claim:xi-change-y` (line 1166), `clm:xi-purification` (line 1265) and
   `clm:lambda-purification` (line 1311). Together they bound the averaged squared trace
   distances between reduced states of the vectors `Φ̃` by `O(√δ/α⁵)`; this is the statement
   `XiChangeTrace` below.
2. Uhlmann + Fuchs–van de Graaf (`L42Uhlmann.lean`), Jensen twice, and Markov over `i`
   (lines 1290–1319). This file proves that part: `unitaryBounds_of_xiChangeTrace`.

The paper's `O(·)` becomes the single constant `K = 3 K₀^{1/4} + 1`, where `K₀` is the constant
in `XiChangeTrace`.
-/

open Matrix
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42

open SkewReal BVYStates GammaReal QInfo

/-! ### Weighted Jensen for `√` and `⁴√` -/

section Jensen

variable {S : Type*} [Fintype S]

/-- Weighted Jensen for `√` (sub-probability weights): `∑ w √a ≤ √(∑ w a)`. -/
theorem wsum_sqrt_le {w a : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s ≤ 1)
    (ha : ∀ s, 0 ≤ a s) : ∑ s, w s * √(a s) ≤ √(∑ s, w s * a s) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => √(w s))
    (fun s => √(w s) * √(a s))
  have e1 : ∀ s, √(w s) * (√(w s) * √(a s)) = w s * √(a s) := fun s => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw s)]
  have e2 : ∀ s, (√(w s) * √(a s)) ^ 2 = w s * a s := fun s => by
    rw [mul_pow, Real.sq_sqrt (hw s), Real.sq_sqrt (ha s)]
  have e3 : ∀ s, √(w s) ^ 2 = w s := fun s => Real.sq_sqrt (hw s)
  simp only [e1, e2, e3] at hcs
  have hA : 0 ≤ ∑ s, w s * a s := Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (ha s)
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  calc _ ≤ (∑ s, w s) * ∑ s, w s * a s := hcs
    _ ≤ 1 * ∑ s, w s * a s := mul_le_mul_of_nonneg_right hw1 hA
    _ = _ := one_mul _

/-- Weighted Jensen for `⁴√ = √ ∘ √`. -/
theorem wsum_sqrt4_le {w a : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s ≤ 1)
    (ha : ∀ s, 0 ≤ a s) : ∑ s, w s * √√(a s) ≤ √√(∑ s, w s * a s) :=
  (wsum_sqrt_le hw hw1 fun s => Real.sqrt_nonneg _).trans
    (Real.sqrt_le_sqrt (wsum_sqrt_le hw hw1 ha))

/-- `∑ w h ≤ ⁴√(∑ w a)` when `h ≤ ⁴√a` pointwise. -/
theorem wsum_le_of {w a h : S → ℝ} (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s ≤ 1)
    (ha : ∀ s, 0 ≤ a s) (hh : ∀ s, h s ≤ √√(a s)) :
    ∑ s, w s * h s ≤ √√(∑ s, w s * a s) :=
  (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hh s) (hw s)).trans
    (wsum_sqrt4_le hw hw1 ha)

/-- `wsum_le_of` for a double sum. -/
theorem wsum2_le_of {S' : Type*} [Fintype S'] {w a h : S → S' → ℝ}
    (hw : ∀ s t, 0 ≤ w s t) (hw1 : ∑ s, ∑ t, w s t ≤ 1)
    (ha : ∀ s t, 0 ≤ a s t) (hh : ∀ s t, h s t ≤ √√(a s t)) :
    ∑ s, ∑ t, w s t * h s t ≤ √√(∑ s, ∑ t, w s t * a s t) := by
  have := wsum_le_of (w := fun p : S × S' => w p.1 p.2) (a := fun p => a p.1 p.2)
    (h := fun p => h p.1 p.2) (fun p => hw p.1 p.2)
    (by rw [Fintype.sum_prod_type']; exact hw1) (fun p => ha p.1 p.2) (fun p => hh p.1 p.2)
  have e : ∀ f : S → S' → ℝ, ∑ s, ∑ t, f s t = ∑ p : S × S', f p.1 p.2 :=
    fun f => (Fintype.sum_prod_type' f).symm
  rw [e, e]; exact this

/-- `v² ≤ T` gives `v ≤ ⁴√(T²)` for `v, T ≥ 0`. -/
theorem le_sqrt4_of_sq_le {v T : ℝ} (hv : 0 ≤ v) (hT : 0 ≤ T) (h : v ^ 2 ≤ T) :
    v ≤ √√(T ^ 2) := by
  rw [Real.sqrt_sq hT, ← Real.sqrt_sq hv]
  exact Real.sqrt_le_sqrt h

/-- `⁴√(K₀ δ^{1/2} / α⁵) = K₀^{1/4} (δ^{1/16})² / α^{5/4}`. -/
theorem sqrt4_eq {K₀ δ α : ℝ} (hK : 0 ≤ K₀) (hδ : 0 ≤ δ) (hα : 0 < α) :
    √√(K₀ * δ ^ (1 / 2 : ℝ) / α ^ 5) = √√K₀ * (δ ^ (1 / 16 : ℝ)) ^ 2 / α ^ (5 / 4 : ℝ) := by
  set z := √√K₀ * (δ ^ (1 / 16 : ℝ)) ^ 2 / α ^ (5 / 4 : ℝ) with hz
  have hz0 : 0 ≤ z := by positivity
  have h1 : (δ ^ (1 / 16 : ℝ)) ^ 8 = δ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
  have h2 : (α ^ (5 / 4 : ℝ)) ^ 4 = α ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le,
      show (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (√√K₀) ^ 4 = K₀ := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hK]
  have hz4 : K₀ * δ ^ (1 / 2 : ℝ) / α ^ 5 = (z ^ 2) ^ 2 := by
    rw [← h1, ← h2, ← h3, hz]; ring
  rw [hz4, Real.sqrt_sq (sq_nonneg z), Real.sqrt_sq hz0]

end Jensen

/-! ### `δ ≥ 0` and `Φ̃` is a unit or zero vector -/

theorem logb_two_natCast_nonneg (k : ℕ) : 0 ≤ Real.logb 2 (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)

/-- `δ ≥ 0` (`eq:delta`): `P(W_C) ≤ 1`. -/
theorem deltaC_nonneg {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} (C : Finset (Fin n))
    (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    {corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)} (hcorr : corr.IsProb)
    (hW : 0 < probWC C G α x₀ y₀ corr) : 0 ≤ deltaC C G α x₀ y₀ corr := by
  have hp1 := Subset.probWC_le_one hG hα0 hα1 hcorr C
  have hl : 0 ≤ Real.logb 2 (1 / probWC C G α x₀ y₀ corr) :=
    Real.logb_nonneg one_lt_two (one_le_one_div hW hp1)
  have hc := logb_two_natCast_nonneg (Fintype.card A * Fintype.card B)
  push_cast at hc
  unfold deltaC
  positivity

/-- `Φ̃ = γ⁻¹ Φ` has norm `1`, or is `0` when `γ = 0`. -/
theorem vnorm_phiTilde_cases {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    vnorm (phiTilde S T ψ) = 0 ∨ vnorm (phiTilde S T ψ) = 1 := by
  by_cases h : gammaN S T ψ = 0
  · left; simp [phiTilde, h, vnorm_zero]
  · exact Or.inr (vnorm_phiTilde S T ψ h)

/-! ### Markov over `i` for three bounds at once -/

section Markov

variable {n : ℕ} (C : Finset (Fin n))

/-- `𝔼_I ⁴√Φ ≤ ⁴√(𝔼_I Φ)`. -/
theorem avgI_sqrt4_le {Φ : COut C → ℝ} (hΦ : ∀ i, 0 ≤ Φ i) :
    avgI C (fun i => √√(Φ i)) ≤ √√(avgI C Φ) :=
  (avgI_sqrt_le C fun i => Real.sqrt_nonneg _).trans (Real.sqrt_le_sqrt (avgI_sqrt_le C hΦ))

open Classical in
/-- Markov's inequality over `i` for three nonnegative functions with `𝔼_I fₖ ≤ c t²/β`: at
most `(3c + 1) t m` indices `i` violate one of `fₖ i ≤ (3c + 1) t / β`. -/
theorem card_three_le (hm : C.card < n) {f₁ f₂ f₃ : COut C → ℝ} (h₁ : ∀ i, 0 ≤ f₁ i)
    (h₂ : ∀ i, 0 ≤ f₂ i) (h₃ : ∀ i, 0 ≤ f₃ i) {c t β : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hβ : 0 < β) (b₁ : avgI C f₁ ≤ c * t ^ 2 / β) (b₂ : avgI C f₂ ≤ c * t ^ 2 / β)
    (b₃ : avgI C f₃ ≤ c * t ^ 2 / β) :
    ((Finset.univ.filter fun i : COut C => ¬ (f₁ i ≤ (3 * c + 1) * t / β ∧
        f₂ i ≤ (3 * c + 1) * t / β ∧ f₃ i ≤ (3 * c + 1) * t / β)).card : ℝ) ≤
      (3 * c + 1) * t * ((n - C.card : ℕ) : ℝ) := by
  set s := (3 * c + 1) * t / β with hs
  set F : COut C → ℝ := fun i => f₁ i + f₂ i + f₃ i with hF
  have hF0 : ∀ i, 0 ≤ F i := fun i => by simp only [hF]; linarith [h₁ i, h₂ i, h₃ i]
  have hFb : avgI C F ≤ 3 * c * t ^ 2 / β := by
    have : avgI C F = avgI C f₁ + avgI C f₂ + avgI C f₃ := by
      rw [hF, avgI_add, avgI_add]
    rw [this]
    calc _ ≤ c * t ^ 2 / β + c * t ^ 2 / β + c * t ^ 2 / β := by linarith
      _ = _ := by ring
  have hsub : (Finset.univ.filter fun i : COut C => ¬ (f₁ i ≤ s ∧ f₂ i ≤ s ∧ f₃ i ≤ s)) ⊆
      Finset.univ.filter fun i => ¬ F i ≤ s := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hFi
    apply hi
    simp only [hF] at hFi
    refine ⟨?_, ?_, ?_⟩ <;> linarith [h₁ i, h₂ i, h₃ i]
  have hm' : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  rcases ht.eq_or_lt with h0 | hpos
  · -- `t = 0`: every `F i` vanishes.
    subst h0
    have hsum : ∑ i, F i ≤ 0 := by
      rw [← mul_avgI C hm]
      have : avgI C F ≤ 0 := by simpa using hFb
      exact mul_nonpos_of_nonneg_of_nonpos hm'.le this
    have hall : ∀ i, F i ≤ s := fun i => by
      have := Finset.single_le_sum (fun j _ => hF0 j) (Finset.mem_univ i)
      simp only [hs, mul_zero, zero_div]; linarith
    have : (Finset.univ.filter fun i => ¬ F i ≤ s) = ∅ :=
      Finset.filter_false_of_mem fun i _ => not_not.mpr (hall i)
    rw [this]; simp
  · have hspos : 0 < s := by positivity
    refine (card_bad_le C hm hF0 hspos hFb).trans ?_
    apply mul_le_mul_of_nonneg_right _ hm'.le
    rw [hs, div_div_div_cancel_right₀ hβ.ne', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (3 * c), mul_nonneg hc hpos.le, mul_nonneg (mul_nonneg hc hc) hpos.le]

end Markov

/-! ### The trace distances bounded by the quantum-information claims -/

section TD

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `‖λ^{E_B}_{r,⊥,⊥} - λ^{E_B}_{r,x,⊥}‖₁`, written through `clm:lambda-purification`
(line 1311) as the distance of the reduced states on `E_B` of `Φ̃_{r,⊥,⊥}` and `Φ̃_{r,x,⊥}`. -/
noncomputable def tdX {i : COut C} (r : RR C X Y A B i) (x : X) : ℝ :=
  traceNorm (traceA (pureState (phiT G α x₀ y₀ C St r x₀ y₀)) -
    traceA (pureState (phiT G α x₀ y₀ C St r x y₀)))

/-- `‖ξ^{E_A}_{r,⊥,⊥} - ξ^{E_A}_{r,⊥,y}‖₁`, written through `clm:xi-purification` (line 1265) as
the distance of the reduced states on `E_A` of `Φ̃_{r,⊥,⊥}` and `Φ̃_{r,⊥,y}`. -/
noncomputable def tdY {i : COut C} (r : RR C X Y A B i) (y : Y) : ℝ :=
  traceNorm (traceB (pureState (phiT G α x₀ y₀ C St r x₀ y₀)) -
    traceB (pureState (phiT G α x₀ y₀ C St r x₀ y)))

/-- `‖ξ^{E_A}_{r,⊥/x,y} - ξ^{E_A}_{r,⊥/x,⊥}‖₁`, written through `clm:xi-purification` as the
distance of the reduced states on `E_A` of `Φ̃_{r,⊥/x,y}` and `Φ̃_{r,⊥/x,⊥}`. -/
noncomputable def tdXY {i : COut C} (r : RR C X Y A B i) (x : X) (y : Y) : ℝ :=
  traceNorm (traceB (pureState (phiTbx G α x₀ y₀ C St r x y)) -
    traceB (pureState (phiTbx G α x₀ y₀ C St r x y₀)))

/-- `𝔼_{R|W_C} 𝔼_X ‖·‖₁²` for `tdX`. -/
noncomputable def avgTdX (i : COut C) : ℝ :=
  ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, G.μX x * tdX G α x₀ y₀ C St r x ^ 2

/-- `𝔼_{R|W_C} 𝔼_Y ‖·‖₁²` for `tdY`. -/
noncomputable def avgTdY (i : COut C) : ℝ :=
  ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ y, G.μY y * tdY G α x₀ y₀ C St r y ^ 2

/-- `𝔼_{R|W_C} 𝔼_{XY} ‖·‖₁²` for `tdXY`. -/
noncomputable def avgTdXY (i : COut C) : ℝ :=
  ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r *
    ∑ x, ∑ y, G.μ x y * tdXY G α x₀ y₀ C St r x y ^ 2

end TD

/-- The quantum-information part of the proof of `lem:unitary_bounds`: `claim:xi-change-x`
(line 1115), `claim:xi-change-y` (line 1166), and the purification claims
`clm:xi-purification` (line 1265) and `clm:lambda-purification` (line 1311), combined with the
conditioning on `X = ⊥` / `Y = ⊥` of lines 1295 and 1309, in the form the last step (lines
1290–1306) uses: for a constant `K₀`,
`𝔼_I 𝔼_{R|W_C} 𝔼 ‖ρ - σ‖₁² ≤ K₀ √δ / α⁵` for the three pairs of reduced states.

Reading: the paper's bound after Jensen is `1 - O(δ^{1/4}/α^{5/2})` for the fidelity
(line 1296), i.e. `O(√δ/α⁵)` for the averaged squared trace distance; we state that. -/
def XiChangeTrace : Prop :=
  ∃ K₀ : ℝ, 0 < K₀ ∧ ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
      G α x₀ y₀ {n} C hG hα0 hα1 St =>
    avgI C (avgTdX G α x₀ y₀ C hG hα0 hα1 St) ≤
        K₀ * deltaC C G α x₀ y₀ St.corr ^ (1 / 2 : ℝ) / α ^ 5 ∧
      avgI C (avgTdY G α x₀ y₀ C hG hα0 hα1 St) ≤
        K₀ * deltaC C G α x₀ y₀ St.corr ^ (1 / 2 : ℝ) / α ^ 5 ∧
      avgI C (avgTdXY G α x₀ y₀ C hG hα0 hα1 St) ≤
        K₀ * deltaC C G α x₀ y₀ St.corr ^ (1 / 2 : ℝ) / α ^ 5


/-! ### Assembly: Jensen and Markov (lines 1290–1319) -/

section Assembly

/-- Two nested Jensen steps: `∑ w ∑ μ v ≤ ⁴√(∑ w ∑ μ T²)` when `v² ≤ T`. -/
theorem nested_le {S S' : Type*} [Fintype S] [Fintype S'] {w : S → ℝ} {μ : S' → ℝ}
    (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s ≤ 1) (hμ : ∀ t, 0 ≤ μ t) (hμ1 : ∑ t, μ t ≤ 1)
    {v T : S → S' → ℝ} (hv : ∀ s t, 0 ≤ v s t) (hT : ∀ s t, 0 ≤ T s t)
    (h : ∀ s t, v s t ^ 2 ≤ T s t) :
    ∑ s, w s * ∑ t, μ t * v s t ≤ √√(∑ s, w s * ∑ t, μ t * T s t ^ 2) :=
  wsum_le_of hw hw1 (fun s => Finset.sum_nonneg fun t _ => mul_nonneg (hμ t) (sq_nonneg _))
    fun s => wsum_le_of hμ hμ1 (fun t => sq_nonneg _)
      fun t => le_sqrt4_of_sq_le (hv s t) (hT s t) (h s t)

/-- `nested_le` with a double inner sum. -/
theorem nested2_le {S S' S'' : Type*} [Fintype S] [Fintype S'] [Fintype S'']
    {w : S → ℝ} {μ : S' → S'' → ℝ}
    (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s ≤ 1) (hμ : ∀ t u, 0 ≤ μ t u)
    (hμ1 : ∑ t, ∑ u, μ t u ≤ 1) {v T : S → S' → S'' → ℝ} (hv : ∀ s t u, 0 ≤ v s t u)
    (hT : ∀ s t u, 0 ≤ T s t u) (h : ∀ s t u, v s t u ^ 2 ≤ T s t u) :
    ∑ s, w s * ∑ t, ∑ u, μ t u * v s t u ≤
      √√(∑ s, w s * ∑ t, ∑ u, μ t u * T s t u ^ 2) :=
  wsum_le_of hw hw1 (fun s => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun u _ =>
      mul_nonneg (hμ t u) (sq_nonneg _))
    fun s => wsum2_le_of hμ hμ1 (fun t u => sq_nonneg _)
      fun t u => le_sqrt4_of_sq_le (hv s t u) (hT s t u) (h s t u)

/-- From pointwise `f ≤ ⁴√Φ` and `𝔼_I Φ ≤ K₀ √δ / α⁵` to
`𝔼_I f ≤ K₀^{1/4} (δ^{1/16})² / α^{5/4}` (Jensen, line 1296). -/
theorem avgI_bound {n : ℕ} (C : Finset (Fin n)) {f Φ : COut C → ℝ} (hΦ : ∀ i, 0 ≤ Φ i)
    (hf : ∀ i, f i ≤ √√(Φ i)) {K₀ δ α : ℝ} (hK : 0 ≤ K₀) (hδ : 0 ≤ δ) (hα : 0 < α)
    (hb : avgI C Φ ≤ K₀ * δ ^ (1 / 2 : ℝ) / α ^ 5) :
    avgI C f ≤ √√K₀ * (δ ^ (1 / 16 : ℝ)) ^ 2 / α ^ (5 / 4 : ℝ) := by
  rw [← sqrt4_eq hK hδ hα]
  exact (avgI_mono C hf).trans ((avgI_sqrt4_le C hΦ).trans
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hb)))

end Assembly

open Classical in
/-- BVY `lem:unitary_bounds` (line 1069), from the quantum-information part of its proof
(`XiChangeTrace`: claims `claim:xi-change-x`, `claim:xi-change-y`, `clm:xi-purification`,
`clm:lambda-purification`). The remaining steps (Uhlmann and Fuchs–van de Graaf, lines
1290–1306 and 1318; Jensen; Markov over `i`) are proved here, with `K = 3 K₀^{1/4} + 1`. -/
theorem unitaryBounds_of_xiChangeTrace (h : XiChangeTrace) : UnitaryBounds := by
  obtain ⟨K₀, hK₀, hP⟩ := h
  refine ⟨3 * √√K₀ + 1, by positivity, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ ι _ _ G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym
  obtain ⟨bX, bY, bXY⟩ := hP X Y A B ι G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym
  choose U hU using fun (i : COut C) (r : RR C X Y A B i) (x : X) =>
    exists_unitary_A (phiT G α x₀ y₀ C St r x₀ y₀) (phiT G α x₀ y₀ C St r x y₀)
      (vnorm_phiTilde_cases _ _ _) (vnorm_phiTilde_cases _ _ _)
  choose V hV using fun (i : COut C) (r : RR C X Y A B i) (y : Y) =>
    exists_unitary_B (phiT G α x₀ y₀ C St r x₀ y₀) (phiT G α x₀ y₀ C St r x₀ y)
      (vnorm_phiTilde_cases _ _ _) (vnorm_phiTilde_cases _ _ _)
  choose W hW' using fun (i : COut C) (r : RR C X Y A B i) (x : X) (y : Y) =>
    exists_unitary_B (phiTbx G α x₀ y₀ C St r x y) (phiTbx G α x₀ y₀ C St r x y₀)
      (vnorm_phiTilde_cases _ _ _) (vnorm_phiTilde_cases _ _ _)
  have hδ := deltaC_nonneg C hG hα0 hα1 St.corr_isProb hW
  have hw := fun i r => lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i r
  have hw1 := fun i => (sum_lawR (hG := hG) (hα0 := hα0) (hα1 := hα1) hW i).le
  have hμX : ∀ x, 0 ≤ G.μX x := fun x => Finset.sum_nonneg fun y _ => G.μ_nonneg x y
  have hμY : ∀ y, 0 ≤ G.μY y := fun y => Finset.sum_nonneg fun x _ => G.μ_nonneg x y
  have hμX1 : ∑ x, G.μX x ≤ 1 := G.sum_μ_le_one
  have hμY1 : ∑ y, G.μY y ≤ 1 := by
    simp only [Game.μY]; rw [Finset.sum_comm]; exact G.sum_μ_le_one
  set f₁ : COut C → ℝ := fun i => ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, G.μX x *
    vnorm (((U i r x : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
      phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y₀) with hf₁
  set f₂ : COut C → ℝ := fun i => ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ y, G.μY y *
    vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (V i r y : Matrix ι ι ℂ)) *ᵥ
      phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x₀ y) with hf₂
  set f₃ : COut C → ℝ := fun i => ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r *
    ∑ x, ∑ y, G.μ x y * vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (W i r x y : Matrix ι ι ℂ)) *ᵥ
      phiTbx G α x₀ y₀ C St r x y - phiTbx G α x₀ y₀ C St r x y₀) with hf₃
  have p₁ : ∀ i, f₁ i ≤ √√(avgTdX G α x₀ y₀ C hG hα0 hα1 St i) := fun i =>
    nested_le (hw i) (hw1 i) hμX hμX1 (fun _ _ => vnorm_nonneg _)
      (fun _ _ => traceNorm_nonneg _) (fun r x => hU i r x)
  have p₂ : ∀ i, f₂ i ≤ √√(avgTdY G α x₀ y₀ C hG hα0 hα1 St i) := fun i =>
    nested_le (hw i) (hw1 i) hμY hμY1 (fun _ _ => vnorm_nonneg _)
      (fun _ _ => traceNorm_nonneg _) (fun r y => hV i r y)
  have p₃ : ∀ i, f₃ i ≤ √√(avgTdXY G α x₀ y₀ C hG hα0 hα1 St i) := fun i =>
    nested2_le (hw i) (hw1 i) G.μ_nonneg G.sum_μ_le_one (fun _ _ _ => vnorm_nonneg _)
      (fun _ _ _ => traceNorm_nonneg _) (fun r x y => hW' i r x y)
  have n₁ : ∀ i, 0 ≤ avgTdX G α x₀ y₀ C hG hα0 hα1 St i := fun i =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hw i r)
      (Finset.sum_nonneg fun x _ => mul_nonneg (hμX x) (sq_nonneg _))
  have n₂ : ∀ i, 0 ≤ avgTdY G α x₀ y₀ C hG hα0 hα1 St i := fun i =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hw i r)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hμY y) (sq_nonneg _))
  have n₃ : ∀ i, 0 ≤ avgTdXY G α x₀ y₀ C hG hα0 hα1 St i := fun i =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hw i r) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (G.μ_nonneg x y) (sq_nonneg _))
  have z₁ : ∀ i, 0 ≤ f₁ i := fun i => Finset.sum_nonneg fun r _ => mul_nonneg (hw i r)
    (Finset.sum_nonneg fun x _ => mul_nonneg (hμX x) (vnorm_nonneg _))
  have z₂ : ∀ i, 0 ≤ f₂ i := fun i => Finset.sum_nonneg fun r _ => mul_nonneg (hw i r)
    (Finset.sum_nonneg fun y _ => mul_nonneg (hμY y) (vnorm_nonneg _))
  have z₃ : ∀ i, 0 ≤ f₃ i := fun i => Finset.sum_nonneg fun r _ => mul_nonneg (hw i r)
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (G.μ_nonneg x y) (vnorm_nonneg _))
  have hsub : (Finset.univ.filter fun i : COut C => ¬ ∃
      (U : RR C X Y A B i → X → Matrix.unitaryGroup ι ℂ)
      (V : RR C X Y A B i → Y → Matrix.unitaryGroup ι ℂ)
      (W : RR C X Y A B i → X → Y → Matrix.unitaryGroup ι ℂ),
      (∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, G.μX x *
        vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ
            phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y₀) ≤
        (3 * √√K₀ + 1) * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ)) ∧
      (∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ y, G.μY y *
        vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
            phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x₀ y) ≤
        (3 * √√K₀ + 1) * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ)) ∧
      (∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (W r x y : Matrix ι ι ℂ)) *ᵥ
            phiTbx G α x₀ y₀ C St r x y - phiTbx G α x₀ y₀ C St r x y₀) ≤
        (3 * √√K₀ + 1) * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ))) ⊆
      Finset.univ.filter fun i : COut C =>
        ¬ (f₁ i ≤ (3 * √√K₀ + 1) * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) /
            α ^ (5 / 4 : ℝ) ∧
          f₂ i ≤ (3 * √√K₀ + 1) * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) /
            α ^ (5 / 4 : ℝ) ∧
          f₃ i ≤ (3 * √√K₀ + 1) * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) /
            α ^ (5 / 4 : ℝ)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun hh => hi ⟨U i, V i, W i, hh⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  exact card_three_le C hm z₁ z₂ z₃ (by positivity) (by positivity) (by positivity)
    (avgI_bound C n₁ p₁ hK₀.le hδ hα0 bX) (avgI_bound C n₂ p₂ hK₀.le hδ hα0 bY)
    (avgI_bound C n₃ p₃ hK₀.le hδ hα0 bXY)

end MIPStar.BVY4.L42
