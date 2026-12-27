import LeanMipstar.ParRep.L43Bound
import LeanMipstar.ParRep.L43Link

/-!
# BVY `lem:norms-are-close` (anchoring paper, line 1081; proof lines 1320–1444)

Per coordinate `i`, the badness `B_i = 2‖·‖₁/α² + 6‖·‖₁ + 2‖·‖₄` (items 1 and 4 of
`lem:classical_skew`) controls both averages (`l43_good`, via `l43_bound` and the link
`l43_link`); `𝔼_I B ≤ 34√δ/α²` and Markov give the lemma with `K = 34` when `δ^{1/4} ≤ α²/2`
(`normsAreClose_small`). The remaining regime is the named hypothesis `L43Gap`, and
`normsAreClose_of_gap : L43Gap → NormsAreClose`.
-/

open scoped ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MIPStar
namespace BVY4
namespace L43

open Finset SkewReal GammaReal BVYStates Skew.SkewSetup

section PerI

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ι ι)

/-- `P_{R_{-i} | Q_i = q, W_C} = cR_q` (`condRQ` in the form of `l43cR`). -/
theorem l43_condRQ_eq (i : COut C) (q : X × Y) (r : RR C X Y A B i) :
    (realSetup C hG hα0 hα1 St.corr_isProb).condRQ i q r =
      l43cR (fun q => G.μ q.1 q.2) ((realSetup C hG hα0 hα1 St.corr_isProb).Hf i) q r := by
  rw [Skew.SkewSetup.condRQ]
  simp only [Skew.SkewSetup.lawOQR_eq, ← Finset.sum_mul]
  rw [Skew.SkewSetup.lawQ_eq, l43cR,
    show ∑ o, (realSetup C hG hα0 hα1 St.corr_isProb).ν o q =
      (realSetup C hG hα0 hα1 St.corr_isProb).νQ q from rfl,
    realSetup_νQ C hG hα0 hα1 St.corr_isProb]

/-- Item 1 of `lem:classical_skew` per coordinate, `‖P_{Ω_i Q_i | W_C} - P_{Ω_i Q_i}‖`. -/
noncomputable def l43tv1 (i : COut C) : ℝ :=
  tvDist ((realSetup C hG hα0 hα1 St.corr_isProb).lawOQ i)
    (realSetup C hG hα0 hα1 St.corr_isProb).νOQ

/-- Item 4 of `lem:classical_skew` per coordinate. -/
noncomputable def l43tv4 (i : COut C) : ℝ :=
  tvDist (jointOf (realSetup C hG hα0 hα1 St.corr_isProb).νQ
      fun _ => (realSetup C hG hα0 hα1 St.corr_isProb).condRQ i (x₀, y₀))
    (jointOf (realSetup C hG hα0 hα1 St.corr_isProb).νQ
      ((realSetup C hG hα0 hα1 St.corr_isProb).condRQ i))

/-- The per-coordinate badness `2‖·‖₁/α² + 6‖·‖₁ + 2‖·‖₄` (line 1395). -/
noncomputable def l43B (i : COut C) : ℝ :=
  2 * l43tv1 hG hα0 hα1 St i / α ^ 2 + 6 * l43tv1 hG hα0 hα1 St i +
    2 * l43tv4 hG hα0 hα1 St i

/-- `A₁ ≤ 2‖P_{Ω_i Q_i|W_C} - P_{Ω_i Q_i}‖` (data processing to the `Q_i` marginal). -/
theorem l43_A1_le (i : COut C) :
    ∑ q : X × Y, |G.μ q.1 q.2 * ∑ r', (realSetup C hG hα0 hα1 St.corr_isProb).Hf i q r' -
      G.μ q.1 q.2| ≤ 2 * l43tv1 hG hα0 hα1 St i := by
  set S := realSetup C hG hα0 hα1 St.corr_isProb
  have h := tvDist_marginalSnd_le (S.lawOQ i) S.νOQ
  have h1 : (fun q => ∑ o, S.lawOQ i (o, q)) = fun q : X × Y =>
      G.μ q.1 q.2 * ∑ r', S.Hf i q r' := by
    funext q
    rw [show ∑ o, S.lawOQ i (o, q) = S.lawQ i q from rfl, Skew.SkewSetup.lawQ_eq,
      realSetup_νQ C hG hα0 hα1 St.corr_isProb]
  have h2 : (fun q => ∑ o, S.νOQ (o, q)) = fun q : X × Y => G.μ q.1 q.2 := by
    funext q
    rw [show ∑ o, S.νOQ (o, q) = S.νQ q from rfl, realSetup_νQ C hG hα0 hα1 St.corr_isProb]
  rw [h1, h2, tvDist] at h
  unfold l43tv1
  linarith

/-- `T₄` is the distance of item 4 of `lem:classical_skew` (`lem:trivial`). -/
theorem l43_T4_eq (i : COut C) :
    ∑ q : X × Y, G.μ q.1 q.2 *
      tvDist (l43cR (fun q => G.μ q.1 q.2) ((realSetup C hG hα0 hα1 St.corr_isProb).Hf i)
          (x₀, y₀))
        (l43cR (fun q => G.μ q.1 q.2) ((realSetup C hG hα0 hα1 St.corr_isProb).Hf i) q) =
      l43tv4 hG hα0 hα1 St i := by
  unfold l43tv4
  rw [tvDist_jointOf_right _ _ _ fun q => by
    rw [realSetup_νQ C hG hα0 hα1 St.corr_isProb]; exact G.μ_nonneg _ _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [realSetup_νQ C hG hα0 hα1 St.corr_isProb]
  congr 2 <;> funext r <;> rw [l43_condRQ_eq]

/-- Nonnegativity of the two distances. -/
theorem l43_tv1_nonneg (i : COut C) : 0 ≤ l43tv1 hG hα0 hα1 St i := tvDist_nonneg _ _
theorem l43_tv4_nonneg (i : COut C) : 0 ≤ l43tv4 hG hα0 hα1 St i := tvDist_nonneg _ _

/-- `B_i ≥ 0`. -/
theorem l43_B_nonneg (i : COut C) : 0 ≤ l43B hG hα0 hα1 St i := by
  have := l43_tv1_nonneg hG hα0 hα1 St i
  have := l43_tv4_nonneg hG hα0 hα1 St i
  unfold l43B; positivity

include hG in
/-- `μ(⊥,⊥) = α²` for an anchored game. -/
theorem l43_anchor_sq : G.μ x₀ y₀ = α ^ 2 := by
  rw [hG.μ_left]
  have : ∑ x, G.μ x y₀ = α := by
    simp only [hG.μ_right, ← Finset.mul_sum, G.sum_μ hG.total_ne, mul_one]
  rw [this]; ring

include hα0 hα1 in
/-- `eq:gamma-def-2`: `γ_{⊥/x,y}² = η γ_{⊥,y}² + (1-η) γ_{x,y}²`, `η = α/2`. -/
theorem l43_gamBx_sq {i : COut C} (r : RR C X Y A B i) (x : X) (y : Y) :
    gamBx G α x₀ y₀ C St r x y ^ 2 = α / 2 * gam G α x₀ y₀ C St r x₀ y ^ 2 +
      (1 - α / 2) * gam G α x₀ y₀ C St r x y ^ 2 := by
  have hη0 : 0 ≤ Game.eta α := by unfold Game.eta; linarith
  have hη1 : Game.eta α ≤ 1 := by unfold Game.eta; linarith
  have hA : ∀ s, (opA G α x₀ C St r s).PosSemidef := fun s =>
    avgOp_posSemidef _ (pX_nonneg _ _ hα0 hα1 s) _ fun x =>
      margOp_posSemidef _ _ (St.alice x).posSemidef _
  have hB : (opB G α x₀ y₀ C St r y).PosSemidef :=
    avgOp_posSemidef _ (qY_nonneg _ _ hα0 hα1 y) _ fun y =>
      margOp_posSemidef _ _ (St.bob y).posSemidef _
  unfold gamBx opAbx
  rw [gammaN_mix_sq hη0 hη1 (hA x₀) (hA x) hB]
  simp only [gam, Game.eta]

/-- BVY `lem:norms-are-close` at one coordinate `i`: if the badness is `≤ s ≤ 1/2`, the two
averages are `≤ 2s` and `≤ 3s`. -/
theorem l43_good (hW : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C) {s : ℝ}
    (hBs : l43B hG hα0 hα1 St i ≤ s) (hs : s ≤ 1 / 2) :
    (∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
        (1 - gam G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤ 2 * s) ∧
    (∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
        (1 - gamBx G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤ 3 * s) := by
  have hbot : lawRbot G α x₀ y₀ C hG hα0 hα1 St i = l43cR (fun q => G.μ q.1 q.2)
      ((realSetup C hG hα0 hα1 St.corr_isProb).Hf i) (x₀, y₀) := by
    funext r; exact l43_condRQ_eq hG hα0 hα1 St i _ r
  rw [hbot]
  have hA1 := l43_A1_le hG hα0 hα1 St i
  have hT4 := l43_T4_eq hG hα0 hα1 St i
  have hα2 : 0 < α ^ 2 := by positivity
  refine l43_bound (fun x y => G.μ x y) ((realSetup C hG hα0 hα1 St.corr_isProb).Hf i)
    (fun r => l43cL C hG hα0 hα1 St r) (fun x y r => gam G α x₀ y₀ C St r x y)
    (fun x y r => gamBx G α x₀ y₀ C St r x y) x₀ y₀ hα0 hα1 (fun x y => G.μ_nonneg x y)
    (G.sum_μ hG.total_ne) (l43_anchor_sq hG) hG.μ_left
    (fun r => l43_cL_nonneg C hG hα0 hα1 St hW r) (fun _ _ _ => gammaN_nonneg _ _ _)
    (fun _ _ _ => gammaN_nonneg _ _ _) (fun q r => l43_link C hG hα0 hα1 St i q r)
    (fun x y r => l43_gamBx_sq hα0 hα1 St r x y) ?_ hs
  rw [hT4]
  refine le_trans ?_ hBs
  unfold l43B
  have h1 : (∑ q : X × Y, |G.μ q.1 q.2 * ∑ r', (realSetup C hG hα0 hα1 St.corr_isProb).Hf i q r' -
      G.μ q.1 q.2|) / α ^ 2 ≤ 2 * l43tv1 hG hα0 hα1 St i / α ^ 2 :=
    div_le_div_of_nonneg_right hA1 hα2.le
  linarith

include hG hα0 hα1 in
/-- `δ ≥ 0` (`eq:delta`), copied from `L42Main.deltaC_nonneg` (not imported). -/
theorem l43_deltaC_nonneg (hW : 0 < probWC C G α x₀ y₀ St.corr) :
    0 ≤ deltaC C G α x₀ y₀ St.corr := by
  have hcorr := St.corr_isProb
  have hp1 : probWC C G α x₀ y₀ St.corr ≤ 1 := by
    rw [probWC_eq C hG hα0 hα1]
    calc _ ≤ ∑ x, ∑ y, ∑ a, ∑ b, (G.pow n).μ x y * St.corr x y a b := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          refine mul_le_of_le_one_right
            (mul_nonneg ((G.pow n).μ_nonneg x y) (hcorr.nonneg x y a b)) ?_
          unfold winC; split_ifs <;> norm_num
      _ = ∑ x, ∑ y, (G.pow n).μ x y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp only [← Finset.mul_sum, hcorr.sum_eq_one x y, mul_one]
      _ ≤ 1 := (G.pow n).sum_μ_le_one
  have hl : 0 ≤ Real.logb 2 (1 / probWC C G α x₀ y₀ St.corr) :=
    Real.logb_nonneg one_lt_two (one_le_one_div hW hp1)
  have hc : 0 ≤ Real.logb 2 ((Fintype.card A * Fintype.card B : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card A * Fintype.card B) with h | h
    · simp [h]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  push_cast at hc
  unfold deltaC
  positivity

/-- `𝔼_I B_i ≤ 34 √δ / α²` (items 1 and 4 of `lem:classical_skew`). -/
theorem l43_avg_B (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ St.corr) :
    avgI C (l43B (C := C) hG hα0 hα1 St) ≤ 34 * √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 := by
  have h1 : (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, l43tv1 (C := C) hG hα0 hα1 St i ≤
      √(deltaC C G α x₀ y₀ St.corr) := real_skew_1 C hG hα0 hα1 St.corr_isProb hm hW
  have h4 : (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, l43tv4 (C := C) hG hα0 hα1 St i ≤
      13 * √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 :=
    real_skew_4 C hG hα0 hα1 St.corr_isProb hm hW
  have e : avgI C (l43B (C := C) hG hα0 hα1 St) =
      (2 / α ^ 2 + 6) * ((1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, l43tv1 (C := C) hG hα0 hα1 St i) +
        2 * ((1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, l43tv4 (C := C) hG hα0 hα1 St i) := by
    simp only [l43B, avgI, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hα2 : 0 < α ^ 2 := by positivity
  have hα21 : α ^ 2 ≤ 1 := by nlinarith
  set d := √(deltaC C G α x₀ y₀ St.corr)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hc : 0 ≤ 2 / α ^ 2 + 6 := by positivity
  have k1 := mul_le_mul_of_nonneg_left h1 hc
  have k : d ≤ d / α ^ 2 := le_div_self hd hα2 hα21
  rw [e]
  have r1 : (2 / α ^ 2 + 6) * d = 2 * (d / α ^ 2) + 6 * d := by ring
  have r2 : 13 * d / α ^ 2 = 13 * (d / α ^ 2) := by ring
  have r3 : 34 * d / α ^ 2 = 34 * (d / α ^ 2) := by ring
  rw [r3]; rw [r2] at h4; rw [r1] at k1
  linarith

open Classical in
/-- The number of bad coordinates in `lem:norms-are-close` with constant `K`. -/
noncomputable def l43Cnt (K : ℝ) : ℝ :=
  ((Finset.univ.filter fun i : COut C => ¬ (
      (∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
        (1 - gam G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤
        K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 2) ∧
      (∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
        (1 - gamBx G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤
        K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 3))).card : ℝ)

/-- More slack in the inner bounds means fewer bad coordinates. -/
theorem l43Cnt_anti (hW : 0 < probWC C G α x₀ y₀ St.corr) {K K' : ℝ} (hK : K ≤ K') :
    l43Cnt (C := C) hG hα0 hα1 St K' ≤ l43Cnt (C := C) hG hα0 hα1 St K := by
  have ht : 0 ≤ deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (l43_deltaC_nonneg hG hα0 hα1 St hW) _
  have h2 : K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 2 ≤
      K' * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 2 := by gcongr
  have h3 : K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 3 ≤
      K' * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 3 := by gcongr
  unfold l43Cnt
  exact_mod_cast Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi ⟨h.1.trans h2, h.2.trans h3⟩

/-- At most `m` coordinates are bad. -/
theorem l43Cnt_le_m (K : ℝ) : l43Cnt (C := C) hG hα0 hα1 St K ≤ ((n - C.card : ℕ) : ℝ) := by
  unfold l43Cnt
  have := Finset.card_le_univ (Finset.univ.filter fun i : COut C => ¬ (
      (∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
        (1 - gam G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤
        K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 2) ∧
      (∑ x, ∑ y, G.μ x y * ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r *
        (1 - gamBx G α x₀ y₀ C St r x y / gam G α x₀ y₀ C St r x₀ y₀) ^ 2 ≤
        K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 3)))
  rw [card_COut] at this
  exact_mod_cast this

/-- BVY `lem:norms-are-close` with `K = 34`, in the regime `δ^{1/4} ≤ α²/2`. -/
theorem l43_count_small (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ St.corr)
    (hsm : deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) ≤ α ^ 2 / 2) :
    l43Cnt (C := C) hG hα0 hα1 St 34 ≤
      34 * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) * ((n - C.card : ℕ) : ℝ) := by
  have hδ := l43_deltaC_nonneg hG hα0 hα1 St hW
  set δ := deltaC C G α x₀ y₀ St.corr with hδdef
  set t := δ ^ (1 / 4 : ℝ) with htdef
  have ht : 0 ≤ t := Real.rpow_nonneg hδ _
  have hδt : δ = (t ^ 2) ^ 2 := by
    rw [htdef, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
  have hsq : √δ = t ^ 2 := by rw [hδt, Real.sqrt_sq (sq_nonneg _)]
  have hα2 : 0 < α ^ 2 := by positivity
  have hα3 : α ^ 3 ≤ α ^ 2 := pow_le_pow_of_le_one hα0.le hα1.le (by norm_num)
  have hα3p : 0 < α ^ 3 := by positivity
  set s := t / α ^ 2 with hsdef
  have hs0 : 0 ≤ s := div_nonneg ht hα2.le
  have hs : s ≤ 1 / 2 := by rw [hsdef, div_le_iff₀ hα2]; linarith
  have hss : s ≤ t / α ^ 3 := div_le_div_of_nonneg_left ht hα3p hα3
  -- the bad set is inside `{i | B i > s}`
  have hsub : l43Cnt (C := C) hG hα0 hα1 St 34 ≤
      ((Finset.univ.filter fun i : COut C => ¬ l43B hG hα0 hα1 St i ≤ s).card : ℝ) := by
    unfold l43Cnt
    exact_mod_cast Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hB
      obtain ⟨g1, g2⟩ := l43_good hG hα0 hα1 St hW i hB hs
      refine hi ⟨g1.trans ?_, g2.trans ?_⟩
      · rw [← htdef, mul_div_assoc]; linarith
      · rw [← htdef, mul_div_assoc]; linarith
  have havg := l43_avg_B hG hα0 hα1 St hm hW
  rw [← hδdef, hsq] at havg
  have hm' : (0 : ℝ) ≤ ((n - C.card : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases ht.eq_or_lt with h0 | hpos
  · -- `δ = 0`: every badness vanishes
    have hz : (Finset.univ.filter fun i : COut C => ¬ l43B hG hα0 hα1 St i ≤ s) = ∅ := by
      refine Finset.filter_false_of_mem fun i _ => not_not.mpr ?_
      have hsum := mul_avgI C hm (l43B (C := C) hG hα0 hα1 St)
      have hle : l43B hG hα0 hα1 St i ≤ ∑ j, l43B hG hα0 hα1 St j :=
        Finset.single_le_sum (fun j _ => l43_B_nonneg hG hα0 hα1 St j) (Finset.mem_univ i)
      have : avgI C (l43B (C := C) hG hα0 hα1 St) ≤ 0 := by
        rw [← h0] at havg; simpa using havg
      nlinarith
    rw [hz] at hsub
    simp only [Finset.card_empty, Nat.cast_zero] at hsub
    have : 0 ≤ 34 * t * ((n - C.card : ℕ) : ℝ) := by positivity
    linarith
  · have hspos : 0 < s := div_pos hpos hα2
    have hb := card_bad_le C hm (fun i => l43_B_nonneg hG hα0 hα1 St i) hspos havg
    have e : 34 * t ^ 2 / α ^ 2 / s = 34 * t := by
      rw [hsdef]; field_simp
    rw [e] at hb
    exact hsub.trans hb

/-- BVY `lem:norms-are-close`, unconditional weak form: with `K = 34` in the inner bounds, the
number of bad coordinates is at most `34 (δ^{1/4}/α²) m` (an extra factor `1/α²`). -/
theorem l43_count_weak (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ St.corr) :
    l43Cnt (C := C) hG hα0 hα1 St 34 ≤
      34 * (deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 2) * ((n - C.card : ℕ) : ℝ) := by
  have ht : 0 ≤ deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (l43_deltaC_nonneg hG hα0 hα1 St hW) _
  have hα2 : 0 < α ^ 2 := by positivity
  have hα21 : α ^ 2 ≤ 1 := by nlinarith
  have hm' : (0 : ℝ) ≤ ((n - C.card : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hsm : deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) ≤ α ^ 2 / 2
  · refine (l43_count_small hG hα0 hα1 St hm hW hsm).trans ?_
    have := le_div_self ht hα2 hα21
    gcongr
  · push_neg at hsm
    have h1 : 1 ≤ 34 * (deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 2) := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)] at hsm
      rw [mul_div_assoc', le_div_iff₀ hα2]; linarith
    calc l43Cnt (C := C) hG hα0 hα1 St 34 ≤ ((n - C.card : ℕ) : ℝ) := l43Cnt_le_m hG hα0 hα1 St 34
      _ ≤ _ := le_mul_of_one_le_left hm' h1

end PerI


/-- BVY `lem:norms-are-close` with `K = 34`, proved in the regime `δ^{1/4} ≤ α²/2` (where the
paper's bound is non-trivial). -/
theorem normsAreClose_small : ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
    G α x₀ y₀ {n} C hG hα0 hα1 St =>
    deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) ≤ α ^ 2 / 2 →
      l43Cnt (C := C) hG hα0 hα1 St 34 ≤
        34 * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) * ((n - C.card : ℕ) : ℝ) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ St hm hW _ hsm =>
    l43_count_small _ _ _ St hm hW hsm

/-- BVY `lem:norms-are-close`, weak form valid for all `δ`: `K = 34` in the inner bounds and at
most `34 (δ^{1/4}/α²) m` bad coordinates. -/
theorem normsAreClose_weak : ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
    G α x₀ y₀ {n} C hG hα0 hα1 St =>
      l43Cnt (C := C) hG hα0 hα1 St 34 ≤
        34 * (deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) / α ^ 2) * ((n - C.card : ℕ) : ℝ) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ St hm hW _ =>
    l43_count_weak _ _ _ St hm hW

/-- The gap: `lem:norms-are-close` in the regime `δ^{1/4} > α²/2`, which the paper does not
treat (its proof gives `1 - O(δ^{1/4}/α²)`, vacuous there, while the claimed `O(δ^{1/4})` fraction
of bad coordinates is not). Stated as a named hypothesis. -/
def L43Gap : Prop :=
  ∃ K : ℝ, 0 < K ∧ ForallSetup fun {X Y A B} _ _ _ _ _ _ _ _ {ι} _ _
      G α x₀ y₀ {n} C hG hα0 hα1 St =>
    α ^ 2 / 2 < deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) →
      l43Cnt (C := C) hG hα0 hα1 St K ≤
        K * deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) * ((n - C.card : ℕ) : ℝ)

/-- BVY `lem:norms-are-close` (line 1081), from the gap hypothesis for large `δ`. -/
theorem normsAreClose_of_gap (h : L43Gap) : NormsAreClose := by
  obtain ⟨K₁, hK₁, h₁⟩ := h
  refine ⟨max 34 K₁, by positivity, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ ι _ _ G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym
  show l43Cnt (C := C) hG hα0 hα1 St (max 34 K₁) ≤ _
  have ht : 0 ≤ deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (l43_deltaC_nonneg hG hα0 hα1 St hW) _
  have hm' : (0 : ℝ) ≤ ((n - C.card : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hsm : deltaC C G α x₀ y₀ St.corr ^ (1 / 4 : ℝ) ≤ α ^ 2 / 2
  · refine (l43Cnt_anti hG hα0 hα1 St hW (le_max_left 34 K₁)).trans
      ((l43_count_small hG hα0 hα1 St hm hW hsm).trans ?_)
    gcongr; exact le_max_left _ _
  · push_neg at hsm
    refine (l43Cnt_anti hG hα0 hα1 St hW (le_max_right 34 K₁)).trans
      ((h₁ X Y A B ι G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym hsm).trans ?_)
    gcongr; exact le_max_right _ _

end L43
end BVY4
end MIPStar
