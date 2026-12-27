import LeanMipstar.ParRep.Anchored

/-! The repetition count is a fixed natural constant times K^18 for base
gap 1/K. The constant depends only on the host theorem and the fixed answer
alphabets. Strict loss is used at the invocation of the decay theorem. -/
noncomputable section
namespace FiniteModules
open MIPStar

def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
def entropy := answerEntropyBound (Fin 8) (Fin 8)

lemma entropy_pos : 0 < entropy :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ _)

def repeated (C : CGame) (n : ℕ) := (C.toGame.anchor half).pow n

theorem amplify_yes (C : CGame) (a : C.nA = 8) (b : C.nB = 8)
    (ht : C.toGame.total ≠ 0) (hy : C.qValue = 1) (n : ℕ) :
    (repeated C n).qValue = 1 := by
  letI : Nonempty (Fin C.nA) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Fin C.nB) := ⟨⟨0, by omega⟩⟩
  change C.toGame.qValue = 1 at hy
  apply le_antisymm (repeated C n).qValue_le_one
  apply le_trans _ ((C.toGame.anchor half).qValue_pow_le n)
  rw [C.toGame.qValue_anchor half ht, hy, sub_self, mul_zero, sub_zero, one_pow]

lemma exponent_bound {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, ∀ K : ℕ, 0 < K →
      anchorBound c (1/2) (1/(8*K)) (L*K^18) entropy ≤ 1/2 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (64 * (2:ℝ)^48 * 8^17 * entropy / c)
  refine ⟨L,fun K hK => ?_⟩
  have hs := entropy_pos
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  let x := c * (1/2)^48 * (1/(8*(K:ℝ)))^17 * ((L*K^18 : ℕ) : ℝ) / entropy
  have hx : 64 * (K:ℝ) ≤ x := by
    calc
      _ = (64 * (2:ℝ)^48 * 8^17 * entropy / c) * (c / (2^48 * 8^17 * entropy)) * K := by
        field_simp
      _ ≤ (L:ℝ) * (c / (2^48 * 8^17 * entropy)) * K := by gcongr
      _ = x := by
        unfold x
        push_cast
        field_simp
  have hexp : 64 * (K:ℝ) ≤ Real.exp x := by linarith only [hx,Real.add_one_le_exp x]
  rw [anchorBound,neg_div,Real.exp_neg]
  change 4 / (1 / (8 * (K:ℝ))) * (Real.exp x)⁻¹ ≤ _
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos x),div_div_eq_mul_div,div_one]
  linarith only [hexp]

theorem amplify_no :
    ∃ L : ℕ, ∀ (C : CGame), C.nA = 8 → C.nB = 8 → C.toGame.total ≠ 0 →
      ∀ K : ℕ, 0 < K → C.qValue ≤ 1 - 1 / (K : ℝ) →
        (repeated C (L*K^18)).qValue ≤ 1/2 := by
  obtain ⟨c,hc,_,decay⟩ := anchored_value_decay
  obtain ⟨L,hL⟩ := exponent_bound hc
  refine ⟨L,?_⟩
  intro C a b ht K hk h
  letI : Nonempty (Fin C.nA) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Fin C.nB) := ⟨⟨0, by omega⟩⟩
  have hp : 0 < (K : ℝ) := by exact_mod_cast hk
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  have hgap : (C.toGame.anchor half).qValue < 1 - 1 / (8 * (K:ℝ)) := by
    change C.toGame.qValue ≤ _ at h
    rw [C.toGame.qValue_anchor half ht,hhalf]
    rw [show (1:ℝ)/(8*K) = (1/K)/8 by ring]
    linarith only [h, one_div_pos.mpr hp]
  have hdec := decay _ _ _ _ C.toGame half ht (by rw [hhalf]; norm_num)
    _ (by positivity) hgap (L*K^18)
  have hS : answerEntropyBound (Fin C.nA) (Fin C.nB) = entropy := by rw [a,b]; rfl
  rw [hS,hhalf] at hdec
  exact hdec.trans (hL K hk)

end FiniteModules
