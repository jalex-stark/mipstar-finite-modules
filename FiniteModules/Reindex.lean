import LeanMipstar.Game.Basic

/-! Relabel both question and answer alphabets. Positive global rescaling
of all question weights leaves the normalized game unchanged. -/
noncomputable section
namespace FiniteModules
open MIPStar

variable {X Y A B X' Y' A' B' : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    (G : Game X Y A B) (H : Game X' Y' A' B')
    (x : X ≃ X') (y : Y ≃ Y') (a : A ≃ A') (b : B ≃ B')

private theorem reindex_le
    (hm : ∀ i j, G.μ i j = H.μ (x i) (y j))
    (hv : ∀ i j s t, G.V i j s t = H.V (x i) (y j) (a s) (b t)) :
    G.qValue ≤ H.qValue := by
  apply G.qValue_le H.qValue_nonneg
  intro d e _ _ _ _ S
  let T : QStrategy X' Y' A' B' d e := {
    ψ := S.ψ
    norm_ψ := S.norm_ψ
    alice i := {
      E u := (S.alice (x.symm i)).E (a.symm u)
      posSemidef _ := (S.alice _).posSemidef _
      sum_eq_one := (Equiv.sum_comp a.symm (S.alice (x.symm i)).E).trans
        (S.alice _).sum_eq_one }
    bob j := {
      E u := (S.bob (y.symm j)).E (b.symm u)
      posSemidef _ := (S.bob _).posSemidef _
      sum_eq_one := (Equiv.sum_comp b.symm (S.bob (y.symm j)).E).trans
        (S.bob _).sum_eq_one } }
  refine le_trans (le_of_eq ?_) (H.le_qValue T)
  unfold Game.winProb
  refine Fintype.sum_equiv x _ _ fun i => Fintype.sum_equiv y _ _ fun j => ?_
  rw [hm]
  congr 1
  refine Fintype.sum_equiv a _ _ fun s => Fintype.sum_equiv b _ _ fun t => ?_
  simp only [hv, QStrategy.corr, T, Equiv.symm_apply_apply]

theorem qValue_equiv {r : ℝ} (hr : r ≠ 0)
    (hw : ∀ i j, G.w i j = r * H.w (x i) (y j))
    (hv : ∀ i j s t, G.V i j s t = H.V (x i) (y j) (a s) (b t)) :
    G.qValue = H.qValue := by
  have ht : G.total = r * H.total := by
    simp only [Game.total, Finset.mul_sum]
    exact Fintype.sum_equiv x _ _ fun i => Fintype.sum_equiv y _ _ (hw i)
  have hm (i j) : G.μ i j = H.μ (x i) (y j) := by
    rw [Game.μ, Game.μ, hw, ht, mul_div_mul_left _ _ hr]
  refine le_antisymm (reindex_le G H x y a b hm hv)
    (reindex_le H G x.symm y.symm a.symm b.symm ?_ ?_)
  · intro i j
    simp only [hm, Equiv.apply_symm_apply]
  · intro i j u v
    simp only [hv, Equiv.apply_symm_apply]

end FiniteModules
