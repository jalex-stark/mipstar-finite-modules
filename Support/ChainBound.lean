import Support.ChainTelescope

/-! Transfer to arbitrary weighted finite families of words. The factor
is the square of the maximum number of binary checks in one row,
independent of the number of rows, labels, or matrix dimension. -/
noncomputable section
namespace Chain
open MIPStar.Connes.AltPort Gadget Finset

variable {E L : Type} {d : ℕ} (q : E → Word L)

theorem row_cs (f : Word.Index q → ℝ) (e : E) :
    rowSum q f e ^ 2 ≤ count q e * rowSum q (fun i => f i ^ 2) e := by
  let g : Option (Fin (q e).letters.length) → ℝ :=
    fun o => o.elim (f (.inl e)) (fun i => f (.inr ⟨e,i⟩))
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    Fintype.sum_option] at h
  exact h

theorem word_bound (u : Word.Label q → UnitaryMatrix d) (e : E) :
    wordLoss (q e) (original q u) ≤
      count q e * rowSum q (fun i => loss (Word.split q i) u) e := by
  have h := (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (telescope q u e) 2).trans
    (row_cs q (binary q u) e)
  simpa only [wordLoss_eq, binary, loss_eq] using h

variable (μ : E → ℝ) [Fintype E]

/-- The exact length-dependent estimate, prior to any worst-case bound. -/
theorem local_bound (hμ : ∀ e, 0 ≤ μ e) (u : Word.Label q → UnitaryMatrix d) :
    (∑ e, μ e * wordLoss (q e) (original q u)) ≤
      ∑ i, sample q μ i * (count q (owner q i) ^ 2 * loss (Word.split q i) u) := by
  rw [average]
  refine sum_le_sum fun e _ => (mul_le_mul_of_nonneg_left (word_bound q u e) (hμ e)).trans_eq ?_
  have he : rowSum q (fun i => count q (owner q i) ^ 2 * loss (Word.split q i) u) e =
      count q e ^ 2 * rowSum q (fun i => loss (Word.split q i) u) e := by
    rw [rowSum, rowSum, mul_add, Finset.mul_sum]
    rfl
  rw [he, sq, mul_assoc (count q e), ← mul_assoc (μ e / count q e),
    div_mul_cancel₀ _ (count_pos q e).ne']

theorem bound (hμ : ∀ e, 0 ≤ μ e) (m : ℕ) (hm : ∀ e, (q e).letters.length ≤ m)
    (u : Word.Label q → UnitaryMatrix d) :
    (∑ e, μ e * wordLoss (q e) (original q u)) ≤
      ((m : ℝ) + 1)^2 * ∑ i, sample q μ i * loss (Word.split q i) u := by
  refine (local_bound q μ hμ u).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (sample q μ i)]
  have hc : count q (owner q i) ≤ (m : ℝ) + 1 :=
    add_le_add_left (Nat.cast_le.mpr (hm _)) _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (count_pos q _).le hc 2)
    (mul_nonneg (sample_nn q μ hμ i) (loss_nn _ _))

end Chain
