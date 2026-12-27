import LeanMipstar.ParRep.L42XLaw

/-!
# Averaging the two per-cell information bounds of BVY `claim:xi-change-x`

The sum of the logarithms of the inverse cell probabilities is bounded by the same
Gibbs inequality as in `cor:hol`. This accounts for the classical answer register
in `eq:local-unitaries-2` before converting back to `eq:delta`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.BVY4.L42.XiX

open SkewReal BVYStates GammaReal QInfo Skew.SkewSetup L43

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  {St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB}
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

local notation "S₀" => realSetup C hG hα0 hα1 St.corr_isProb
local notation "H₀" => hol S₀

/-- BVY `eq:claim23-1`, `eq:local-unitaries-2`. Split off the surprisal of `W_C` and
bound the remaining conditional entropy by the logarithm of the answer alphabet. -/
theorem sum_log_cell_le (hm : C.card < n) (hW : 0 < (H₀).pW) :
    ∑ s, (H₀).QTV s * Real.logb 2 (1 / cellProb G α x₀ y₀ C St s) ≤
      Real.logb 2 (1 / (H₀).pW) + Real.logb 2 (Fintype.card ((CIn C → A) × (CIn C → B))) := by
  have hsplit : ∀ s, (H₀).QTV s * Real.logb 2 (1 / cellProb G α x₀ y₀ C St s) =
      (H₀).QTV s * Real.logb 2 (1 / (H₀).pW) +
        (H₀).QTV s * Real.logb 2 ((H₀).PT s.1 / (H₀).QTV s) := by
    intro s
    by_cases hs : (H₀).QTV s = 0
    · simp only [hs, zero_mul, add_zero]
    have hp := prior_ne hG hα0 hα1 hW s hs
    have hz := cellProb_pos hG hα0 hα1 hm hW s hs
    rw [← mul_add, ← Real.logb_mul (one_div_ne_zero hW.ne') (div_ne_zero hp hs)]
    congr 2
    field_simp
    rw [posterior hG hα0 hα1 hm hW s hs, mul_comm]
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, HolSetup.sum_QTV hW, one_mul]
  refine add_le_add le_rfl ?_
  have hc : (0 : ℝ) < (H₀).Vstar.card := by
    exact_mod_cast (HolSetup.Vstar_nonempty hW).card_pos
  refine le_trans (b := Real.logb 2 (H₀).Vstar.card) ?_
    (Real.logb_le_logb_of_le one_lt_two hc (by exact_mod_cast Finset.card_le_univ _))
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (HolSetup.sum_QTV_log_le hW) (Real.log_pos one_lt_two).le

/-- BVY `claim:xi-change-x`. Dropping the nonnegative terms on `C` can only decrease
the sum of the individual mutual informations. -/
theorem sum_out_le (f : Fin n → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ i : COut C, f i.1 ≤ ∑ k, f k := by
  calc
    _ = ∑ k ∈ Finset.univ.image (fun i : COut C => i.1), f k :=
      (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg hf

/-- BVY `eq:xi-change-1`, `eq:xi-change-2`. Exchange the sums over coordinates and
over supported cells. The extended-real product at a null event is zero, so neither
normalization nor conversion to a real number requires any assumption there. -/
theorem average_le (hm : C.card < n) (hW : 0 < (H₀).pW)
    (I : Smp C X Y A B → Fin n → ℝ)
    (J : ∀ i : COut C, X ⊕ Y → RR C X Y A B i → EReal)
    (hI : ∀ s, (H₀).QTV s ≠ 0 → (∀ k, 0 ≤ I s k) ∧
      ∑ k, I s k ≤ Real.logb 2 (1 / cellProb G α x₀ y₀ C St s))
    (hJ : ∀ i o r, (H₀).QTV (ins i o r) ≠ 0 → (I (ins i o r) i.1 : EReal) = J i o r) :
    ((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) * ∑ i, ∑ o, ∑ r,
        (lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : EReal) * J i o r ≤
      (deltaC C G α x₀ y₀ St.corr : EReal) := by
  have he (i : COut C) : ∑ o, ∑ r,
      (lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : EReal) * J i o r =
        ((∑ s, (H₀).QTV s * I s i.1 : ℝ) : EReal) := by
    rw [sum_ins i (fun s => (H₀).QTV s * I s i.1)]
    simp only [lawOR, sum_q_lawOQR, ereal_coe_finset_sum, EReal.coe_mul]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases hs : (H₀).QTV (ins i o r) = 0
    · simp [hs]
    · rw [hJ i o r hs]
  simp only [he, ← ereal_coe_finset_sum, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  rw [← delta_eq C hG hα0 hα1 St.corr_isProb, δ, card_COut, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (sum_log_cell_le hG hα0 hα1 hm hW)
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.mul_sum]
  by_cases hs : (H₀).QTV s = 0
  · simp [hs]
  obtain ⟨h0, h1⟩ := hI s hs
  exact mul_le_mul_of_nonneg_left ((sum_out_le (I s) h0).trans h1) (HolSetup.QTV_nonneg hW s)

end MIPStar.BVY4.L42.XiX
