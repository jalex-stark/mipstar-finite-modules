import LeanMipstar.ParRep.L52Sym
import LeanMipstar.ParRep.L52Win
import LeanMipstar.ParRep.Subset

/-!
# BVY `thm:anchorpr_quantum` (Section 5.2, line 1573), from the Section 4 hypotheses

`anchorPRQuantum_of : LocalUnitaries → MainLemma → AnchorPRQuantum` follows the proof at BVY
lines 1704–1773:

* a strategy for `Gⁿ` of local dimensions `≤ d` is padded to `ℂ^d ⊗ ℂ^d` and made symmetric
  (`symReduction`, line 1585);
* `prop:subset` (`subsetProp`) gives `C` with `𝔼_I P(W_i | W_C) ≥ 1 - ε/2`;
* `prop:local_unitaries` gives the unitaries and `lem:anchorpr_main_lemma` the bound
  `𝔼_I ‖P_model - P_full‖ ≤ β δ^{1/16}/α³ ≤ ε/4` (our `tvDist` carries the factor `1/2`, so the
  winning probabilities differ by at most twice it);
* some `i` and then some `r` give a strategy `S_r` for `G` winning with probability `≥ 1 - ε`.

The constant is `c = ln 2 / (18 (4β)^16)`, where `β` is the constant of the main lemma for the
constant `K` of `prop:local_unitaries`. The case `α = 1` (allowed by the statement, excluded by
Sections 3–4) is direct: then `μ` is supported on `x = x₀`, where every answer wins.
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false

namespace MIPStar

namespace BVY4

namespace L52

open SkewReal BVYStates GammaReal Skew.SkewSetup

/-- A tensor-product strategy has nonempty local spaces and, at any questions, nonempty answer
sets (the state is a unit vector and the POVMs sum to the identity). -/
theorem nonempty_of_qStrategy {X Y A B ιA ιB : Type*} [Fintype A] [Fintype B] [Fintype ιA]
    [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] (S : QStrategy X Y A B ιA ιB) (x : X)
    (y : Y) : Nonempty ιA ∧ Nonempty ιB ∧ Nonempty A ∧ Nonempty B := by
  have hne : Nonempty (ιA × ιB) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := S.norm_ψ
    simp [dotProduct, Finset.univ_eq_empty] at this
  obtain ⟨⟨i, j⟩⟩ := hne
  refine ⟨⟨i⟩, ⟨j⟩, ?_, ?_⟩
  · by_contra h
    rw [not_nonempty_iff] at h
    have h1 := congrFun (congrFun (S.alice x).sum_eq_one i) i
    simp [Finset.univ_eq_empty] at h1
  · by_contra h
    rw [not_nonempty_iff] at h
    have h1 := congrFun (congrFun (S.bob y).sum_eq_one j) j
    simp [Finset.univ_eq_empty] at h1

/-- The case `α = 1` of `thm:anchorpr_quantum`: a game anchored with `α = 1` puts no weight on
`x ≠ x₀`, so a deterministic strategy on `ℂ ⊗ ℂ` wins with probability `1`. -/
theorem entReq_le_one_of_isAnchored_one {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [Nonempty A] [Nonempty B] {G : Game X Y A B} {x₀ : X} {y₀ : Y}
    (hG : G.IsAnchored 1 x₀ y₀) {q : ℝ} (hq : q ≤ 1) : G.entReq q ≤ 1 := by
  classical
  have hz : ∀ x y, x ≠ x₀ → G.μ x y = 0 := by
    intro x y hx
    have h1 := hG.μ_left y
    rw [one_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at h1
    have h2 : ∑ x ∈ Finset.univ.erase x₀, G.μ x y = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => G.μ_nonneg x y).1 h2 x
      (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)
  let f : X → A := fun _ => Classical.arbitrary A
  let g : Y → B := fun _ => Classical.arbitrary B
  have hw : G.winProb (QStrategy.ofDet f g).corr = 1 := by
    rw [QStrategy.corr_ofDet, Game.winProb_detCorr]
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_).trans
      (G.sum_μ hG.total_ne)
    by_cases hx : x = x₀
    · subst hx
      rw [if_pos (hG.V_left y _ _), mul_one]
    · rw [hz x y hx, zero_mul]
  have := Game.entReq_le_of (G := G) (p := q) (d := 1)
    ⟨1, ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      QStrategy.ofDet f g, by simp, by simp, hw⟩, hq⟩
  exact_mod_cast this

/-- BVY line 1585 with padding: a strategy of local dimensions `≤ d` has the same correlation
as a strategy on `ℂ^d ⊗ ℂ^d` whose state has the symmetric form `eq:psi-sym`. -/
theorem exists_symState_fin {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB]
    (S : QStrategy X Y A B ιA ιB) (a₀ : A) (b₀ : B) {d : ℕ} (hA : Fintype.card ιA ≤ d)
    (hB : Fintype.card ιB ≤ d) :
    ∃ T : QStrategy X Y A B (Fin d) (Fin d), T.corr = S.corr ∧ IsSymState T.ψ := by
  let P := S.pad (Fin (d - Fintype.card ιA)) (Fin (d - Fintype.card ιB)) a₀ b₀
  have eA : ιA ⊕ Fin (d - Fintype.card ιA) ≃ Fin d :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]; omega)
  have eB : ιB ⊕ Fin (d - Fintype.card ιB) ≃ Fin d :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]; omega)
  obtain ⟨T, hT, hsym⟩ := symReduction X Y A B (Fin d) (P.reindex eA eB)
  exact ⟨T, by rw [hT, QStrategy.corr_reindex, QStrategy.corr_pad], hsym⟩

/-- `log₂ (4/(ε P)) ≥ 0` for `0 < ε, P ≤ 1`. -/
theorem logb_four_div_nonneg {ε P : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hP0 : 0 < P)
    (hP1 : P ≤ 1) : 0 ≤ Real.logb 2 (4 / (ε * P)) := by
  refine Real.logb_nonneg one_lt_two ?_
  rw [le_div_iff₀ (mul_pos hε0 hP0)]
  nlinarith

/-- The arithmetic of BVY lines 1736–1745: with `L = log₂ (4/(ε P(W)))`, `|C| ≤ (8/ε) L` and
`18 s L ≤ Q ε n` where `Q = α⁴⁸ε¹⁶/(4β)¹⁶`, the quantity `δ` of `eq:delta` lies in `[0, Q]`. -/
theorem delta_le_of_bounds {ε α β s N k m PW PWC lab : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 1 ≤ β) (hs : 1 ≤ s) (hN : 0 < N)
    (hPW : 0 < PW) (hPWC : PW ≤ PWC) (hPWC1 : PWC ≤ 1)
    (hL : Real.logb 2 (4 / (ε * PW)) * (18 * s) ≤ α ^ 48 * ε ^ 16 / (4 * β) ^ 16 * ε * N)
    (hk0 : 0 ≤ k) (hk : k ≤ 8 / ε * Real.logb 2 (4 / (ε * PW))) (hm : m = N - k)
    (hlab0 : 0 ≤ lab) (hlab : lab ≤ s) :
    0 ≤ 1 / m * (Real.logb 2 (1 / PWC) + k * lab) ∧
      1 / m * (Real.logb 2 (1 / PWC) + k * lab) ≤ α ^ 48 * ε ^ 16 / (4 * β) ^ 16 := by
  set L := Real.logb 2 (4 / (ε * PW)) with hLdef
  set Q := α ^ 48 * ε ^ 16 / (4 * β) ^ 16 with hQ
  have hQ1 : Q ≤ 1 := by
    rw [hQ, div_le_one (by positivity)]
    calc α ^ 48 * ε ^ 16 ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hα0.le hα1) (pow_le_one₀ hε0.le hε1) (by positivity)
            zero_le_one
      _ = 1 := one_mul 1
      _ ≤ (4 * β) ^ 16 := one_le_pow₀ (by linarith)
  have hQ0 : 0 ≤ Q := by positivity
  have hPWC0 : 0 < PWC := lt_of_lt_of_le hPW hPWC
  have hL0 : 0 ≤ L := logb_four_div_nonneg hε0 hε1 hPW (hPWC.trans hPWC1)
  have hlg0 : 0 ≤ Real.logb 2 (1 / PWC) := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ hPWC0]; linarith
  have hlg : Real.logb 2 (1 / PWC) ≤ L := by
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    rw [div_le_div_iff₀ hPWC0 (mul_pos hε0 hPW)]
    nlinarith
  have hkε : k * ε ≤ 8 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0] at hk
    exact hk
  have hQε : Q * ε * N ≤ ε * N := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ1 hε0.le) hN.le
    linarith
  have h1 : k * (18 * s) * ε ≤ 8 * N * ε := by
    calc k * (18 * s) * ε = k * ε * (18 * s) := by ring
      _ ≤ 8 * L * (18 * s) := mul_le_mul_of_nonneg_right hkε (by positivity)
      _ = 8 * (L * (18 * s)) := by ring
      _ ≤ 8 * N * ε := by linarith
  have h2 : k * (18 * s) ≤ 8 * N := le_of_mul_le_mul_right h1 hε0
  have hk2 : 2 * k ≤ N := by nlinarith
  have hm2 : N / 2 ≤ m := by rw [hm]; linarith
  have hm0 : 0 < m := by linarith
  have hnum : (Real.logb 2 (1 / PWC) + k * lab) * ε ≤ 9 * L * s := by
    have a1 : Real.logb 2 (1 / PWC) * ε ≤ L * s := by
      calc Real.logb 2 (1 / PWC) * ε ≤ Real.logb 2 (1 / PWC) * 1 :=
            mul_le_mul_of_nonneg_left hε1 hlg0
        _ ≤ L * 1 := by linarith
        _ ≤ L * s := mul_le_mul_of_nonneg_left hs hL0
    have a2 : k * ε * lab ≤ 8 * L * s := mul_le_mul hkε hlab hlab0 (by positivity)
    nlinarith
  refine ⟨mul_nonneg (by positivity) (add_nonneg hlg0 (mul_nonneg hk0 hlab0)), ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ hm0]
  refine le_of_mul_le_mul_right ?_ hε0
  have h3 : Q * ε * N ≤ 2 * (Q * ε * m) := by
    have := mul_le_mul_of_nonneg_left hm2 (mul_nonneg hQ0 hε0.le)
    nlinarith
  nlinarith

/-- From `δ ≤ (ε α³/(4β))¹⁶` (and `δ ≥ 0`): `β δ^{1/16}/α³ ≤ ε/4`. -/
theorem beta_rpow_le {ε α β δ : ℝ} (hε0 : 0 < ε) (hα0 : 0 < α) (hβ : 1 ≤ β) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ α ^ 48 * ε ^ 16 / (4 * β) ^ 16) : β * δ ^ (1 / 16 : ℝ) / α ^ 3 ≤ ε / 4 := by
  have hβ0 : 0 < β := by linarith
  have hQ : α ^ 48 * ε ^ 16 / (4 * β) ^ 16 = (ε * α ^ 3 / (4 * β)) ^ 16 := by ring
  have ht : 0 ≤ ε * α ^ 3 / (4 * β) := by positivity
  have h1 : δ ^ (1 / 16 : ℝ) ≤ ε * α ^ 3 / (4 * β) := by
    rw [show (1 / 16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ by norm_num]
    have := Real.rpow_le_rpow hδ0 (hδ.trans_eq hQ) (by positivity : (0 : ℝ) ≤ ((16 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast ht (by norm_num)] at this
  rw [div_le_iff₀ (by positivity)]
  calc β * δ ^ (1 / 16 : ℝ) ≤ β * (ε * α ^ 3 / (4 * β)) :=
        mul_le_mul_of_nonneg_left h1 hβ0.le
    _ = ε / 4 * α ^ 3 := by field_simp

/-- BVY lines 1704–1708: from `(4/ε) exp(-c α⁴⁸ ε¹⁷ n/s) ≤ P(W)` with `c = ln 2/(18 (4β)¹⁶)`,
`18 s log₂ (4/(ε P(W))) ≤ Q ε n` where `Q = α⁴⁸ε¹⁶/(4β)¹⁶`. -/
theorem logb_bound {ε α β s n PW : ℝ} (hε0 : 0 < ε) (hβ : 1 ≤ β) (hs : 0 < s) (hPW : 0 < PW)
    (hp : 4 / ε * Real.exp (-(Real.log 2 / (18 * (4 * β) ^ 16) * α ^ 48 * ε ^ 17 * n) / s) ≤
      PW) :
    Real.logb 2 (4 / (ε * PW)) * (18 * s) ≤ α ^ 48 * ε ^ 16 / (4 * β) ^ 16 * ε * n := by
  set T := Real.log 2 / (18 * (4 * β) ^ 16) * α ^ 48 * ε ^ 17 * n / s with hT
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have he : Real.exp (-(Real.log 2 / (18 * (4 * β) ^ 16) * α ^ 48 * ε ^ 17 * n) / s) =
      (Real.exp T)⁻¹ := by rw [neg_div, Real.exp_neg]
  rw [he, mul_inv_le_iff₀ (Real.exp_pos _), div_le_iff₀ hε0] at hp
  have h1 : 4 / (ε * PW) ≤ Real.exp T := by
    rw [div_le_iff₀ (mul_pos hε0 hPW)]
    linarith [show PW * Real.exp T * ε = Real.exp T * (ε * PW) by ring]
  have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
  rw [show Real.logb 2 (Real.exp T) = T / Real.log 2 by rw [Real.logb, Real.log_exp]] at h2
  have h3 : T / Real.log 2 = α ^ 48 * ε ^ 16 / (4 * β) ^ 16 * ε * n / (18 * s) := by
    rw [hT]
    field_simp
  rw [h3, le_div_iff₀ (by positivity)] at h2
  exact h2

section Main

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- BVY lines 1752–1761: if `𝔼_I P(W_i | W_C) ≥ 1 - ε/2` and `𝔼_I ‖P_model - P_full‖ ≤ ε/4`,
then for some `i ∉ C` the model law wins with probability `≥ 1 - ε`. -/
theorem exists_i_lawModel_win {ι : Type} [Fintype ι] [DecidableEq ι] (G : Game X Y A B)
    (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n)) (hG : G.IsAnchored α x₀ y₀)
    (hα0 : 0 < α) (hα1 : α < 1)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ι ι) (hCn : C.card < n)
    (U : (i : COut C) → RR C X Y A B i → X → Matrix ι ι ℂ)
    (V : (i : COut C) → RR C X Y A B i → Y → Matrix ι ι ℂ) (ε : ℝ)
    (hsub : 1 - ε / 2 ≤ avgI C fun i =>
      probWC (insert i.1 C) G α x₀ y₀ St.corr / probWC C G α x₀ y₀ St.corr)
    (htv : avgI C (fun i => tvDist (lawModel G α x₀ y₀ C hG hα0 hα1 St i U V)
      (lawFull G α x₀ y₀ C St i)) ≤ ε / 4) :
    ∃ i, 1 - ε ≤ ∑ p, lawModel G α x₀ y₀ C hG hα0 hα1 St i U V p * winI G p := by
  set M : COut C → ℝ := fun i => ∑ p, lawModel G α x₀ y₀ C hG hα0 hα1 St i U V p * winI G p
    with hM
  set T : COut C → ℝ := fun i => tvDist (lawModel G α x₀ y₀ C hG hα0 hα1 St i U V)
      (lawFull G α x₀ y₀ C St i) with hT
  have h1 : ∀ i : COut C, probWC (insert i.1 C) G α x₀ y₀ St.corr /
      probWC C G α x₀ y₀ St.corr ≤ M i + 2 * T i := fun i => by
    rw [← sum_lawFull_win G α x₀ y₀ C St i]
    exact sum_win_le_add_tvDist _ _ _ (winI_nonneg G) (winI_le_one G)
  have h2 := avgI_mono C h1
  rw [avgI_add C M (fun i => 2 * T i), avgI_const_mul C 2 T] at h2
  exact exists_le_of_avgI hCn M (1 - ε) (by linarith)

/-- BVY lines 1704–1773 for a symmetric strategy on `ℂ^d ⊗ ℂ^d` with `α < 1`, given the
consequence of `prop:local_unitaries` and `lem:anchorpr_main_lemma` (`hTV`): some strategy for
`G` on `ℂ^d ⊗ ℂ^d` wins with probability at least `1 - ε`. -/
theorem exists_win_of_sym (G : Game X Y A B) {α : ℝ} {x₀ : X} {y₀ : Y}
    (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1) {β : ℝ} (hβ : 1 ≤ β) {d n : ℕ}
    (hTV : ∀ (C : Finset (Fin n))
      (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) (Fin d) (Fin d)),
      C.card < n → 0 < probWC C G α x₀ y₀ St.corr → IsSymState St.ψ →
      ∃ (U : (i : COut C) → RR C X Y A B i → X → Matrix.unitaryGroup (Fin d) ℂ)
        (V : (i : COut C) → RR C X Y A B i → Y → Matrix.unitaryGroup (Fin d) ℂ),
        avgI C (fun i => tvDist
          (lawModel G α x₀ y₀ C hG hα0 hα1 St i (fun i r x => (U i r x : Matrix _ _ ℂ))
            (fun i r y => (V i r y : Matrix _ _ ℂ)))
          (lawFull G α x₀ y₀ C St i)) ≤
        β * deltaC C G α x₀ y₀ St.corr ^ (1 / 16 : ℝ) / α ^ 3)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) (Fin d) (Fin d))
    (hSym : IsSymState St.ψ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (a₀ : A) (b₀ : B)
    (hW : 0 < probWC Finset.univ G α x₀ y₀ St.corr)
    (hL : Real.logb 2 (4 / (ε * probWC Finset.univ G α x₀ y₀ St.corr)) *
      (18 * answerEntropyBound A B) ≤ α ^ 48 * ε ^ 16 / (4 * β) ^ 16 * ε * n) :
    ∃ S : QStrategy X Y A B (Fin d) (Fin d), 1 - ε ≤ G.winProb S.corr := by
  set PW := probWC Finset.univ G α x₀ y₀ St.corr with hPWdef
  set s := answerEntropyBound A B with hsdef
  have hs : 1 ≤ s := le_max_right _ _
  have hcorr := St.corr_isProb
  have hPW1 : PW ≤ 1 := Subset.probWC_le_one hG hα0 hα1 hcorr _
  have hL0 := logb_four_div_nonneg hε0 hε1 hW hPW1
  have hQ1 : α ^ 48 * ε ^ 16 / (4 * β) ^ 16 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc α ^ 48 * ε ^ 16 ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hα0.le hα1.le) (pow_le_one₀ hε0.le hε1) (by positivity)
            zero_le_one
      _ = 1 := one_mul 1
      _ ≤ (4 * β) ^ 16 := one_le_pow₀ (by linarith)
  have hn : 16 / ε * Real.logb 2 (4 / (ε * PW)) ≤ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε0]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ1 hε0.le)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith
  obtain ⟨C, hCk, hCn, hsub⟩ :=
    subsetProp X Y A B (Fin d) (Fin d) G α x₀ y₀ n hG hα0 hα1 St ε hε0 hε1 hW hn
  have hWC : PW ≤ probWC C G α x₀ y₀ St.corr :=
    Subset.probWC_anti hG hα0 hα1 hcorr (Finset.subset_univ C)
  have hWC0 : 0 < probWC C G α x₀ y₀ St.corr := lt_of_lt_of_le hW hWC
  obtain ⟨U, V, htv⟩ := hTV C St hCn hWC0 hSym
  -- the bound on `δ`
  have hAB : (1 : ℝ) ≤ (Fintype.card A : ℝ) * Fintype.card B := by
    have hA : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a₀⟩
    have hB : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos_iff.2 ⟨b₀⟩
    nlinarith
  have hlab0 : 0 ≤ Real.logb 2 ((Fintype.card A : ℝ) * Fintype.card B) :=
    Real.logb_nonneg one_lt_two hAB
  have hlab : Real.logb 2 ((Fintype.card A : ℝ) * Fintype.card B) ≤ s := by
    rw [hsdef, answerEntropyBound, Fintype.card_prod, Nat.cast_mul]
    exact le_max_left _ _
  have hN : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hCn
  have hm : ((n - C.card : ℕ) : ℝ) = n - C.card := by rw [Nat.cast_sub hCn.le]
  obtain ⟨hδ0, hδ⟩ := delta_le_of_bounds hε0 hε1 hα0 hα1.le hβ hs hN hW hWC
    (Subset.probWC_le_one hG hα0 hα1 hcorr _) hL (Nat.cast_nonneg _) hCk hm hlab0 hlab
  have hβδ := beta_rpow_le hε0 hα0 hβ hδ0 hδ
  have htv' : _ ≤ ε / 4 := htv.trans hβδ
  -- choose `i`, then `r`
  obtain ⟨i, hi⟩ := exists_i_lawModel_win G α x₀ y₀ C hG hα0 hα1 St hCn
    (fun i r x => (U i r x : Matrix (Fin d) (Fin d) ℂ))
    (fun i r y => (V i r y : Matrix (Fin d) (Fin d) ℂ)) ε hsub htv'
  have hUu : ∀ r x, (U i r x : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U i r x : Matrix _ _ ℂ) = 1 :=
    fun r x => by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem (U i r x).2
  have hVu : ∀ r y, (V i r y : Matrix (Fin d) (Fin d) ℂ)ᴴ * (V i r y : Matrix _ _ ℂ) = 1 :=
    fun r y => by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem (V i r y).2
  choose S hS using fun r => exists_strategy_ge_qLaw G α x₀ y₀ C St hα0 hα1 r
    (fun x => (U i r x : Matrix (Fin d) (Fin d) ℂ))
    (fun y => (V i r y : Matrix (Fin d) (Fin d) ℂ)) (hUu r) (hVu r) a₀ b₀
  have h3 := sum_lawModel_win_le G α x₀ y₀ C St hG hα0 hα1 hWC0 i
    (fun i r x => (U i r x : Matrix (Fin d) (Fin d) ℂ))
    (fun i r y => (V i r y : Matrix (Fin d) (Fin d) ℂ)) S hS
  obtain ⟨r, hr⟩ := exists_le_of_sum_weights (lawR G α x₀ y₀ C hG hα0 hα1 St i)
    (fun r => G.winProb (S r).corr)
    (fun r => lawR_nonneg (hG := hG) (hα0 := hα0) (hα1 := hα1) hWC0 i r)
    (sum_lawR hWC0 i) (1 - ε) (hi.trans h3)
  exact ⟨S r, hr⟩

end Main

/-- BVY `thm:anchorpr_quantum` (line 1573), proof at lines 1704–1773, from
`prop:local_unitaries` (`LocalUnitaries`) and `lem:anchorpr_main_lemma` (`MainLemma`), with
`prop:subset` (`subsetProp`) and the symmetric-state reduction (`symReduction`) proved. The
constant is `c = ln 2/(18 (4β)¹⁶)`. -/
theorem anchorPRQuantum_of (hLU : LocalUnitaries) (hML : MainLemma) : AnchorPRQuantum := by
  obtain ⟨K, hK, hLU⟩ := hLU
  obtain ⟨β, hβ, hML⟩ := hML K hK
  have hβ0 : 0 < β := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / (18 * (4 * β) ^ 16), by positivity, ?_, ?_⟩
  · have h16 : (16 : ℝ) < 18 * (4 * β) ^ 16 := by
      have : (1 : ℝ) ≤ (4 * β) ^ 16 := one_le_pow₀ (by linarith)
      linarith
    rw [show 1 / (16 * Real.logb 2 (Real.exp 1)) = Real.log 2 / 16 by
      rw [Real.logb, Real.log_exp]; field_simp]
    exact div_lt_div_of_pos_left hl2 (by norm_num) h16
  intro X Y A B _ _ _ _ G α x₀ y₀ hG hα0 hα1 ε hε0 hε1 n p hp
  classical
  refine le_iInf₂ fun d hd => ?_
  obtain ⟨_, ⟨ιA, ιB, i1, i2, i3, i4, St', hA, hB, rfl⟩, hpv⟩ := hd
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hG.total_ne (by simp [Game.total, Finset.univ_eq_empty])
  have hY : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hG.total_ne (by simp [Game.total, Finset.univ_eq_empty])
  obtain ⟨x⟩ := hX
  obtain ⟨y⟩ := hY
  obtain ⟨hιA, -, hAn, hBn⟩ := nonempty_of_qStrategy St' (fun _ => x) (fun _ => y)
  have hwin1 := (G.pow n).winProb_le_one St'.corr_isProb
  have hn : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at hp
    have : 4 / ε ≤ 1 := hp.trans (hpv.trans hwin1)
    rw [div_le_one hε0] at this
    linarith
  have h0 : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨a₀⟩ : Nonempty A := ⟨(Classical.arbitrary (Fin n → A)) ⟨0, h0⟩⟩
  obtain ⟨b₀⟩ : Nonempty B := ⟨(Classical.arbitrary (Fin n → B)) ⟨0, h0⟩⟩
  have hd1 : 0 < d := lt_of_lt_of_le (Fintype.card_pos_iff.2 hιA) hA
  rcases hα1.lt_or_eq with hα1 | rfl
  · obtain ⟨St, hcorr, hSym⟩ := exists_symState_fin St' (fun _ => a₀) (fun _ => b₀) hA hB
    have hPW : probWC Finset.univ G α x₀ y₀ St.corr = (G.pow n).winProb St'.corr := by
      rw [probWC_univ_eq_winProb hG hα0 hα1, hcorr]
    have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
    have hW : 0 < probWC Finset.univ G α x₀ y₀ St.corr := hPW ▸ (hp0.trans_le hpv)
    have hs : 0 < answerEntropyBound A B := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hL := logb_bound hε0 hβ hs hW (hp.trans (hpv.trans hPW.symm.le))
    obtain ⟨S, hS⟩ := exists_win_of_sym G hG hα0 hα1 hβ
      (fun C St hCn hWC hSym => by
        obtain ⟨U, V, hlu⟩ := hLU X Y A B (Fin d) G α x₀ y₀ n C hG hα0 hα1 St hCn hWC hSym
        exact ⟨U, V, hML X Y A B (Fin d) G α x₀ y₀ n C hG hα0 hα1 St hCn hWC hSym U V hlu⟩)
      St hSym hε0 hε1 a₀ b₀ hW hL
    exact Game.entReq_le_of ⟨_, ⟨Fin d, Fin d, inferInstance, inferInstance, inferInstance,
      inferInstance, S, by simp, by simp, rfl⟩, hS⟩
  · haveI : Nonempty A := ⟨a₀⟩
    haveI : Nonempty B := ⟨b₀⟩
    have hq : 1 - ε ≤ 1 := by linarith
    exact (entReq_le_one_of_isAnchored_one hG hq).trans (by exact_mod_cast hd1)

/-- The corollary of BVY `thm:anchorpr_quantum` (`thm:main-informal`, line 277, as derived at
line 1588): the project's `AnchoredParallelRepetition`, from `prop:local_unitaries` and
`lem:anchorpr_main_lemma`. -/
theorem anchoredParallelRepetition_of (hLU : LocalUnitaries) (hML : MainLemma) :
    AnchoredParallelRepetition :=
  anchoredParallelRepetition_of_anchorPRQuantum (anchorPRQuantum_of hLU hML)

end L52

end BVY4

end MIPStar
