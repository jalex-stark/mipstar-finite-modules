import FiniteModules.Amplify
import FiniteModules.Dense
import FiniteModules.Reindex

/-! A literal CGame table for the anchored parallel power. Zero is the
anchor digit. Original question i is digit i+1. The least significant
digit represents coordinate zero. Weights are scaled by 4^n. -/
namespace FiniteModules
open MIPStar

def expand (n i : ℕ) : List ℕ := if i = 0 then List.range n else [i-1]

def baseWeight (C : CGame) (x y : ℕ) : ℕ :=
  ((expand C.nX x).map fun i => ((expand C.nY y).map fun j => C.weight i j).sum).sum

def baseWin (C : CGame) (x y a b : ℕ) : Bool :=
  decide (x = 0 ∨ y = 0 ∨ (x-1,y-1,a,b) ∈ C.wins)

def digit (m i k : ℕ) := i / m^k % m

def repeatWeight (p : CGame × ℕ) (q : Questions) :=
  ((List.range p.2).map (fun k => baseWeight p.1
    (digit (p.1.nX+1) q.1 k) (digit (p.1.nY+1) q.2 k))).prod

def repeatWin (p : CGame × ℕ) (q : Play) :=
  (List.range p.2).all fun k => baseWin p.1
    (digit (p.1.nX+1) q.1 k) (digit (p.1.nY+1) q.2.1 k)
    (digit p.1.nA q.2.2.1 k) (digit p.1.nB q.2.2.2 k)

def repeatCode (p : CGame × ℕ) :=
  dense ((p.1.nX+1)^p.2) ((p.1.nY+1)^p.2) (p.1.nA^p.2) (p.1.nB^p.2)
    (repeatWeight p) (repeatWin p)

lemma sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]

lemma prod_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i := by
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range, Finset.prod_range]

theorem base_weight (C : CGame) (x : Fin (C.nX+1)) (y : Fin (C.nY+1)) :
    (baseWeight C x y : ℝ) = 4 * (C.toGame.anchor half).w
      (finSuccEquiv C.nX x) (finSuccEquiv C.nY y) := by
  have hh : (half : ℝ) = 1/2 := rfl
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp [baseWeight, expand, sum_range, hh, Game.total, CGame.toGame] <;> ring

theorem base_win (C : CGame) (x : Fin (C.nX+1)) (y : Fin (C.nY+1))
    (a : Fin C.nA) (b : Fin C.nB) :
    baseWin C x y a b = (C.toGame.anchor half).V
      (finSuccEquiv C.nX x) (finSuccEquiv C.nY y) a b := by
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp [baseWin, CGame.toGame]

def decodeQ (m n : ℕ) : Fin ((m+1)^n) ≃ (Fin n → Option (Fin m)) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) (finSuccEquiv m))

lemma decodeQ_apply {m n : ℕ} (i : Fin ((m+1)^n)) (k : Fin n) :
    decodeQ m n i k = finSuccEquiv m (finFunctionFinEquiv.symm i k) := rfl

lemma digit_eq {m n : ℕ} (i : Fin (m^n)) (k : Fin n) :
    digit m i k = (finFunctionFinEquiv.symm i k).val := rfl

lemma all_range (n : ℕ) (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i = true := by
  simp [Fin.forall_iff]

/-- Includes n=0, duplicate input weights, zero totals and out-of-range entries. -/
theorem repeat_exact (C : CGame) (n : ℕ) :
    (repeatCode (C,n)).qValue = (repeated C n).qValue := by
  refine qValue_equiv _ _ (decodeQ C.nX n) (decodeQ C.nY n)
    finFunctionFinEquiv.symm finFunctionFinEquiv.symm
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

end FiniteModules
