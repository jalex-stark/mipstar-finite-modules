import LeanMipstar.ParRep.L42XCell
import LeanMipstar.ParRep.L42YLink

/-!
# BVY §4.2, the cell weights in `claim:xi-change-x`

In `eq:claim23-1`, the full register `R` has law `QTV`. On its support both conditional
question laws are products of probability distributions. We identify the common normalizer
of the two reduced states with `P(W_C) QTV(r) / P_T(ω)`, including the coarse answers in `r`.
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

/-- BVY `claim:xi-change-x`. Factor the marginal of the dependency-breaking variable
on its support. Conditioning on an impossible message need not give a probability law. -/
theorem dm_on_support (o : X ⊕ Y) (ho : (S₀).νO o ≠ 0) :
    (S₀).νO o = G.pDM α x₀ y₀ o ∧ (∑ x, G.pXgivenDM α x₀ o x) = 1 ∧
      (∑ y, G.pYgivenDM α y₀ o y) = 1 := by
  have he : (S₀).νO o = G.pDM α x₀ y₀ o * (∑ x, G.pXgivenDM α x₀ o x) *
      ∑ y, G.pYgivenDM α y₀ o y := by
    change ∑ q : X × Y, G.pHat α x₀ y₀ o q.1 q.2 = _
    rw [Fintype.sum_prod_type]
    simp only [Game.pHat_eq, ← Finset.mul_sum, ← Finset.sum_mul]
  have hx := (sum_pXgivenDM01 G α x₀ o).resolve_left fun hz => ho (by rw [he, hz]; ring)
  have hy := (sum_pYgivenDM01 G α y₀ o).resolve_left fun hz => ho (by rw [he, hz]; ring)
  exact ⟨by rw [he, hx, hy, mul_one, mul_one], hx, hy⟩

/-- BVY `eq:claim23-1`. A positive posterior weight requires positive prior weight. -/
theorem prior_ne (hW : 0 < (H₀).pW) (s : Smp C X Y A B) (hs : (H₀).QTV s ≠ 0) :
    (H₀).PT s.1 ≠ 0 := by
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact HolSetup.PT_ne_zero hW hu

/-- BVY `claim:xi-change-x`. Every message outside `C` lies in the marginal support. -/
theorem msg_ne (hW : 0 < (H₀).pW) (s : Smp C X Y A B) (hs : (H₀).QTV s ≠ 0) (j : COut C) :
    (S₀).νO (s.1.2 j) ≠ 0 := by
  have ht := prior_ne hG hα0 hα1 hW s hs
  change P0 C G s.1.1 * (∏ k, (S₀).νO (s.1.2 k)) ≠ 0 at ht
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ _)

/-- BVY `claim:xi-change-x`. The two product distributions in the Raz argument are
normalized coordinate by coordinate, both on and off `C`. -/
theorem questions_normalized (hW : 0 < (H₀).pW) (s : Smp C X Y A B)
    (hs : (H₀).QTV s ≠ 0) (k : Fin n) :
    (∑ x, aW G α x₀ (oS C s) k x) = 1 ∧ (∑ y, bW G α y₀ (oS C s) k y) = 1 := by
  unfold aW bW oS oOf
  by_cases hk : k ∈ C
  · rw [glue_of_mem C _ _ hk]
    simp
  · rw [glue_of_not_mem C _ _ hk]
    exact (dm_on_support hG hα0 hα1 _ (msg_ne hG hα0 hα1 hW s hs ⟨k, hk⟩)).2

/-- BVY `eq:claim23-1`. The leave-one-out normalizers equal one on every supported cell. -/
theorem normalizers (hW : 0 < (H₀).pW) {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i)
    (hs : (H₀).QTV (ins i o r) ≠ 0) :
    l43ZX (G := G) (α := α) (x₀ := x₀) C r = 1 ∧
      l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r = 1 := by
  have hp := questions_normalized hG hα0 hα1 hW _ hs
  constructor
  · refine Finset.prod_eq_one fun k _ => ?_
    split_ifs with hk
    · rfl
    · simpa only [aW_oS_ins, if_neg hk] using (hp k).1
  · refine Finset.prod_eq_one fun k _ => ?_
    split_ifs with hk
    · rfl
    · simpa only [bW_oS_ins G α x₀ y₀, if_neg hk] using (hp k).2

/-- BVY `eq:claim23-1`. The prior splits into its coordinate `i` and all other factors. -/
theorem prior_ins (hW : 0 < (H₀).pW) {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i)
    (hs : (H₀).QTV (ins i o r) ≠ 0) :
    (H₀).PT (ins i o r).1 = P0 C G r.1 * (G.pDM α x₀ y₀ o *
      ∏ j : {j // j ≠ i}, G.pDM α x₀ y₀ (r.2.1 j)) := by
  change P0 C G r.1 * (∏ j, (S₀).νO ((ins i o r).1.2 j)) = _
  have h := fun j => (dm_on_support hG hα0 hα1 _ (msg_ne hG hα0 hα1 hW _ hs j)).1
  rw [Finset.prod_congr rfl (fun j _ => h j), Fintype.prod_eq_mul_prod_subtype_ne _ i, ins_at]
  simp only [ins_ne]

/-- BVY `eq:claim23-1`. The probability of the coarse answers, given the full message. -/
noncomputable def cellProb (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) (C : Finset (Fin n))
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (s : Smp C X Y A B) : ℝ :=
  expect St.ψ (SA G α x₀ C St s ⊗ₖ TB G α y₀ C St s)

/-- BVY `eq:claim23-1`. The conditional law factors as the prior times the coarse
answer probability divided by the probability of winning. On the support, `W_C` holds. -/
theorem posterior_ins (hW : 0 < (H₀).pW) {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i)
    (hs : (H₀).QTV (ins i o r) ≠ 0) :
    (H₀).pW * (H₀).QTV (ins i o r) =
      (H₀).PT (ins i o r).1 * cellProb G α x₀ y₀ C St (ins i o r) := by
  obtain ⟨hx, hy⟩ := normalizers hG hα0 hα1 hW o r hs
  have hq : (H₀).QTV (ins i o r) =
      G.pDM α x₀ y₀ o * l43cL C hG hα0 hα1 St r * cellProb G α x₀ y₀ C St (ins i o r) := by
    rw [← sum_q_lawOQR (S := S₀), Fintype.sum_prod_type, Finset.sum_comm,
      cellProb, SA_ins St hα0 hα1 o r hx, TB_ins St hα0 hα1 o r hy, opBo_eq,
      expect_kron_avgOp]
    simp only [XiY.sum_x_lawOQR hG hα0 hα1, Finset.mul_sum]
  have hf : fr C G r.1 r.2.2 = 1 := by
    by_contra hne
    have hz : fr C G r.1 r.2.2 = 0 := by
      unfold fr at hne ⊢
      split_ifs at hne ⊢
      · exact (hne rfl).elim
      · rfl
    apply hs
    rw [hq, l43cL, hz]
    ring
  rw [prior_ins hG hα0 hα1 hW o r hs, hq, l43cL, hx, hy, hf]
  change (H₀).pW * (_ * (_ / (H₀).pW) * _) = _
  field_simp

/-- BVY `eq:claim23-1`. Identify the likelihood ratio without selecting a preferred
coordinate outside `C`. Such a coordinate exists by the hypotheses of §4. -/
theorem posterior (hm : C.card < n) (hW : 0 < (H₀).pW) (s : Smp C X Y A B)
    (hs : (H₀).QTV s ≠ 0) :
    (H₀).pW * (H₀).QTV s = (H₀).PT s.1 * cellProb G α x₀ y₀ C St s := by
  obtain ⟨i⟩ := nonempty_COut C hm
  obtain ⟨⟨o, r⟩, rfl⟩ := (insEquiv i).surjective s
  exact posterior_ins hG hα0 hα1 hW o r hs

/-- BVY `claim:xi-change-x`. Only cells with a positive normalizer contribute. -/
theorem cellProb_pos (hm : C.card < n) (hW : 0 < (H₀).pW) (s : Smp C X Y A B)
    (hs : (H₀).QTV s ≠ 0) : 0 < cellProb G α x₀ y₀ C St s := by
  have hp := mul_pos hW (lt_of_le_of_ne (HolSetup.QTV_nonneg hW s) (Ne.symm hs))
  rw [posterior hG hα0 hα1 hm hW s hs] at hp
  exact pos_of_mul_pos_right hp ((H₀).PT_nonneg _)

end MIPStar.BVY4.L42.XiX
