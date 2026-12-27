import Support.ChainBound

/-!
# Matching upper bound for the canonical extension

Set every private label equal to the corresponding suffix. Then each
multiplication has zero cost and the only possible error is the final
sign check, whose conditional probability is the reciprocal row size.
-/
noncomputable section
namespace Chain
open MIPStar.Connes.AltPort Gadget Finset

variable {E L : Type} {d : ℕ} (q : E → Word L) (u : L → UnitaryMatrix d)

def pack {X : CMatrix d} (h : IsU X) : UnitaryMatrix d := ⟨X,h.left,h.right⟩

def extend (i : Word.Label q) : UnitaryMatrix d :=
  pack (Word.extend_unitary q (u := mat u) (fun l => isU_val (u l)) i)

theorem mat_extend : mat (extend q u) = Word.extend q 1 (mat u) := rfl

@[simp] theorem original_extend : original q (extend q u) = u := by
  funext l
  exact Subtype.ext rfl

theorem extend_step (e : E) (i : Fin (q e).letters.length) :
    loss (Word.split q (.inr ⟨e,i⟩)) (extend q u) = 0 := by
  have h : residual (Word.split q (.inr ⟨e,i⟩)) (extend q u) = 0 := by
    let v := mat (extend q u)
    change (Word.old q (q e).letters[i.val]).eval 1 v *
      (Word.site q e (i.val+1)).eval 1 v - (Word.site q e i.val).eval 1 v = 0
    dsimp only [v]
    rw [mat_extend, Word.eval_old, Word.eval_site, Word.eval_site,
      List.drop_eq_getElem_cons i.isLt, Word.eval]
    exact sub_self _
  rw [← loss_eq, h, rectHSNorm_zero]
  norm_num

theorem extend_final (e : E) :
    loss (Word.split q (.inl e)) (extend q u) = wordLoss (q e) u := by
  rw [← loss_eq, ← wordLoss_eq]
  change binary q (extend q u) (.inl e) ^ 2 = _
  rw [← final_check, claimed, mat_extend, Word.eval_site, List.drop_zero]
  rfl

theorem extend_row (e : E) :
    rowSum q (fun i => loss (Word.split q i) (extend q u)) e = wordLoss (q e) u := by
  simp [rowSum, extend_step, extend_final]

/-- Exact satisfaction is preserved, even on rows carrying zero mass. -/
theorem solves (h : Word.Holds q 1 (mat u)) :
    Solves (Word.split q) 1 (mat (extend q u)) := by
  rw [mat_extend]
  exact Word.compile q (one_mul _) h

variable (μ : E → ℝ) [Fintype E]

theorem extend_cost :
    (∑ i, sample q μ i * loss (Word.split q i) (extend q u)) =
      ∑ e, μ e / count q e * wordLoss (q e) u := by
  rw [average]
  exact sum_congr rfl fun e _ => by rw [extend_row]

theorem extend_bound (hμ : ∀ e, 0 ≤ μ e) :
    (∑ i, sample q μ i * loss (Word.split q i) (extend q u)) ≤
      ∑ e, μ e * wordLoss (q e) u := by
  rw [extend_cost]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ ((Sec7.matrixTrace (Fin d)).nn _)
  apply div_le_self (hμ e)
  unfold count
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

end Chain
