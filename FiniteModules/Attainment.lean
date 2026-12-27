import FiniteModules.Reduction

/-! Perfect finite strategies survive anchoring, taking the tensor
power and encoding the result in a natural-weight CGame. In particular
the stronger conclusion concerns the very same computable map that
has the soundness bound. -/
noncomputable section
namespace FiniteModules
open MIPStar
open Nat.Partrec (Code)

section
variable {X Y A B D E : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem encode_perfect (C : CGame) (G : Game X Y A B)
    (x : Fin C.nX ≃ X) (y : Fin C.nY ≃ Y) (a : Fin C.nA ≃ A) (b : Fin C.nB ≃ B)
    (S : QStrategy X Y A B D E) (win : G.winProb S.corr = 1)
    {r : ℝ} (hr : r ≠ 0)
    (hw : ∀ i j, C.toGame.w i j = r * G.w (x i) (y j))
    (hv : ∀ i j s t, C.toGame.V i j s t = G.V (x i) (y j) (a s) (b t)) :
    Perfect C := by
  let T : QStrategy (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) D E := {
    ψ := S.ψ
    norm_ψ := S.norm_ψ
    alice i := {
      E s := (S.alice (x i)).E (a s)
      posSemidef _ := (S.alice _).posSemidef _
      sum_eq_one := (Equiv.sum_comp a (S.alice (x i)).E).trans (S.alice _).sum_eq_one }
    bob j := {
      E t := (S.bob (y j)).E (b t)
      posSemidef _ := (S.bob _).posSemidef _
      sum_eq_one := (Equiv.sum_comp b (S.bob (y j)).E).trans (S.bob _).sum_eq_one } }
  refine ⟨_,_,T.reindex (Fintype.equivFin D) (Fintype.equivFin E),?_⟩
  rw [QStrategy.corr_reindex,← win]
  have ht : C.toGame.total = r * G.total := by
    simp only [Game.total, Finset.mul_sum]
    exact Fintype.sum_equiv x _ _ fun i => Fintype.sum_equiv y _ _ (hw i)
  have hm (i j) : C.toGame.μ i j = G.μ (x i) (y j) := by
    rw [Game.μ, Game.μ, hw, ht, mul_div_mul_left _ _ hr]
  unfold Game.winProb
  refine Fintype.sum_equiv x _ _ fun i => Fintype.sum_equiv y _ _ fun j => ?_
  rw [hm]
  congr 1
  refine Fintype.sum_equiv a _ _ fun s => Fintype.sum_equiv b _ _ fun t => ?_
  rw [hv]
  rfl

end

theorem repeat_perfect {C : CGame} (a : C.nA = 8) (b : C.nB = 8)
    (ht : C.toGame.total ≠ 0) (hy : Perfect C) (n : ℕ) :
    Perfect (repeatCode (C,n)) := by
  obtain ⟨d,e,S,h⟩ := hy
  let U := S.anchorExt ⟨0, by omega⟩ ⟨0, by omega⟩
  have hu : (C.toGame.anchor half).winProb U.corr = 1 := by
    rw [Game.winProb_anchor C.toGame half ht U.corr_isProb]
    unfold U
    rw [QStrategy.restrict_anchorExt,h,sub_self,mul_zero,sub_zero]
  have hp : (repeated C n).winProb (U.pow n).corr = 1 := by
    rw [repeated,QStrategy.corr_pow,Game.winProb_pow_prodCorr,hu,one_pow]
  refine encode_perfect _ _ (decodeQ C.nX n) (decodeQ C.nY n)
    finFunctionFinEquiv.symm finFunctionFinEquiv.symm (U.pow n) hp
    (show (4:ℝ)^n ≠ 0 by positivity) ?_ ?_
  · intro i j
    change ((repeatCode (C,n)).weight i j : ℝ) = (4:ℝ)^n *
      ∏ k : Fin n, (C.toGame.anchor half).w (decodeQ _ _ i k) (decodeQ _ _ j k)
    unfold repeatCode
    rw [dense_weight, repeatWeight, prod_range, Nat.cast_prod]
    simp only [digit_eq, base_weight, decodeQ_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i j s t
    rw [show (repeatCode (C,n)).toGame.V i j s t = repeatWin (C,n) (i,j,s,t) from
      dense_accept (repeatWeight (C,n)) (repeatWin (C,n)) i j s t]
    apply Bool.eq_iff_iff.mpr
    rw [repeatWin, all_range]
    simp only [repeated, Game.pow, decide_eq_true_eq, digit_eq, base_win]
    rfl

def Attained : Prop :=
  ∃ f : Code → CGame, Computable f ∧ ∀ c : Code,
    ((c.eval 0).Dom → Perfect (f c)) ∧ (¬(c.eval 0).Dom → (f c).qValue ≤ 1 / 2)

theorem Attained.to_gap (h : Attained) : HaltingReducesToQValueGap := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,fun c => ⟨fun hc => perfect_value ((h c).1 hc),(h c).2⟩⟩

theorem finish_perfect {G : Code → CGame} {b : Code → ℕ} (hg : Regular G)
    (hb : Computable b) (yes : ∀ c, (c.eval 0).Dom → Perfect (G c))
    (no : NoRapid G b) : Attained := by
  obtain ⟨j,hj⟩ := uniform_gap no
  obtain ⟨L,hL⟩ := amplify_no
  let n := fun c => L * denominator b j c ^ 18
  have hd : Computable (denominator b j) :=
    Effective.pow.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const (j+2)) hb) (Computable.const (j+1))
  have hn : Computable n :=
    Primrec.nat_mul.to_comp.comp (Computable.const L)
      (Effective.pow.to_comp.comp hd (Computable.const 18))
  refine ⟨fun c => repeatCode (G c, n c),
    Effective.repeat_primrec.to_comp.comp (hg.1.pair hn), fun c => ?_⟩
  obtain ⟨ha,hb',ht⟩ := hg.2 c
  refine ⟨fun h => repeat_perfect ha hb' ht (yes c h) _,fun h => ?_⟩
  rw [repeat_exact]
  exact hL _ ha hb' ht _ (denominator_pos b j c) (hj c h)

end FiniteModules
