import LeanMipstar.ParRep.EntReq

/-!
# Anchored parallel repetition: the main theorem as a hypothesis, and its corollary

BVY, `thm:anchorpr_quantum` (line 1573) is stated as the `Prop`
`MIPStar.AnchoredParallelRepetition`; `thm:main-informal` (line 277) is derived from it
(`MIPStar.qValue_anchor_pow_le`), following the proof at line 1588.

Conventions: `log` in the paper is base 2 (the constant is bounded by `1 / (16 log e)`, which is
`ln 2 / 16` only for base-2 logarithms, and Pinsker's inequality is used with an explicit
`ln`), so `s = max (log₂ |A × B|) 1`. The `α`-anchored game is `H.anchor α` for an arbitrary
finite game `H` with nonzero total weight (the paper's question distribution must exist).
-/

open scoped Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MIPStar

/-- The quantity `s = max {log |A × B|, 1}` of BVY (line 1580), with `log` base 2. -/
noncomputable def answerEntropyBound (A B : Type*) [Fintype A] [Fintype B] : ℝ :=
  max (Real.logb 2 (Fintype.card (A × B))) 1

/-- The decay bound `(4/ε) exp(-c α⁴⁸ ε¹⁷ n / s)` of BVY, equation `eq:p` (line 1577). -/
noncomputable def anchorBound (c α ε : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  4 / ε * Real.exp (-(c * α ^ 48 * ε ^ 17 * n) / s)

/-- BVY, `thm:anchorpr_quantum` (line 1573), as a named hypothesis: there is a constant
`0 < c < 1/(16 log₂ e)` such that for every finite game `H` (with nonzero total weight), every
`0 < α ≤ 1`, every `0 < ε ≤ 1`, every `n` and every `p ≥ (4/ε) exp(-c α⁴⁸ ε¹⁷ n / s)`,
`𝓔((H_⊥)ⁿ, p) ≥ 𝓔(H_⊥, 1 - ε)`, where `H_⊥ = H.anchor α`. `𝓔` is `Game.entReq`, which equals
the paper's `𝓔` (`Game.entReqSym`) for nonempty answer sets (`Game.entReqSym_eq_entReq`). -/
def AnchoredParallelRepetition : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 / (16 * Real.logb 2 (Real.exp 1)) ∧
    ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
      (H : Game X Y A B) (α : unitInterval), H.total ≠ 0 → 0 < (α : ℝ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (n : ℕ) (p : ℝ),
        anchorBound c α ε n (answerEntropyBound A B) ≤ p →
        (H.anchor α).entReq (1 - ε) ≤ ((H.anchor α).pow n).entReq p

namespace Game

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- A strategy of local dimensions at most `d` winning with probability at least `p` bounds the
entanglement requirement by `d`. -/
theorem entReq_le_of {G : Game X Y A B} {p : ℝ} {d : ℕ} (h : ∃ v ∈ G.qWinSet d, p ≤ v) :
    G.entReq p ≤ d :=
  iInf₂_le d h

/-- A finite entanglement requirement is witnessed by a strategy. -/
theorem exists_of_entReq_ne_top {G : Game X Y A B} {p : ℝ} (h : G.entReq p ≠ ⊤) :
    ∃ d, ∃ v ∈ G.qWinSet d, p ≤ v := by
  by_contra hn
  push_neg at hn
  apply h
  simp only [entReq]
  refine iInf₂_eq_top.mpr fun d hd => ?_
  obtain ⟨v, hv, hpv⟩ := hd
  exact absurd hpv (not_le.mpr (hn d v hv))

end Game

/-- BVY, `thm:main-informal` (line 277), derived from `thm:anchorpr_quantum` as in the proof at
line 1588: if `ω*(H_⊥) < 1 - ε` then `ω*(H_⊥ⁿ) ≤ (4/ε) exp(-c α⁴⁸ ε¹⁷ n / s)` for all `n`.
The paper assumes `0 < α < 1`, `n ≥ 1` and leaves `ε > 0` implicit; the proof needs only
`0 < α` and `0 < ε` (and `ε ≤ 1` follows from `ω* ≥ 0`). -/
theorem qValue_anchor_pow_le (hAPR : AnchoredParallelRepetition) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / (16 * Real.logb 2 (Real.exp 1)) ∧
      ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        (H : Game X Y A B) (α : unitInterval), H.total ≠ 0 → 0 < (α : ℝ) →
        ∀ ε : ℝ, 0 < ε → (H.anchor α).qValue < 1 - ε → ∀ n : ℕ,
          ((H.anchor α).pow n).qValue ≤ anchorBound c α ε n (answerEntropyBound A B) := by
  obtain ⟨c, hc0, hc1, h⟩ := hAPR
  refine ⟨c, hc0, hc1, ?_⟩
  intro X Y A B _ _ _ _ H α hT hα ε hε hq n
  classical
  by_contra hlt
  push_neg at hlt
  set p := anchorBound c α ε n (answerEntropyBound A B)
  have hp0 : 0 ≤ p := by
    simp only [p, anchorBound]; positivity
  have hε1 : ε ≤ 1 := by linarith [(H.anchor α).qValue_nonneg]
  obtain ⟨ιA, ιB, _, _, _, _, S, hS⟩ := ((H.anchor α).pow n).exists_qStrategy_gt hp0 hlt
  have hfin : ((H.anchor α).pow n).entReq p ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ((max (Fintype.card ιA) (Fintype.card ιB) : ℕ) : ℕ∞))
      (ENat.coe_ne_top _) (Game.entReq_le_of ⟨_, ⟨ιA, ιB, inferInstance, inferInstance,
        inferInstance, inferInstance, S, le_max_left _ _, le_max_right _ _, rfl⟩, hS.le⟩)
  have h1 := h X Y A B H α hT hα ε hε hε1 n p le_rfl
  obtain ⟨d, v, hv, hv1⟩ := Game.exists_of_entReq_ne_top (ne_top_of_le_ne_top hfin h1)
  obtain ⟨ιA', ιB', _, _, _, _, S', -, -, rfl⟩ := hv
  have := (H.anchor α).le_qValue S'
  linarith

end MIPStar
