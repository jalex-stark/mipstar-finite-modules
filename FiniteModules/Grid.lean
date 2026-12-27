import FiniteModules.Effective
import FiniteModules.Diagonal

/-! A total CGame on a padded grid. The predicate accepts exactly when
the visible tuple occurs in no forbidden list. All weights are one. -/
noncomputable section
namespace FiniteModules.Grid
open MIPStar Primrec Finset
variable (v : List Play)

def size := (v.map fun p => p.1 + p.2.1).sum + 1
def accept (p : Play) := decide (p ∉ v)
def game := dense (size v) (size v) 8 8 (fun _ => 1) (accept v)

theorem sizePR : Primrec size :=
  nat_add.comp (Effective.listSum (list_map (g := fun _ (p : Play) => p.1+p.2.1)
    .id (.mk (nat_add.comp (fst.comp snd) (fst.comp (snd.comp snd)))))) (const 1)

theorem gamePR : Primrec game := by
  apply Effective.dense_primrec sizePR sizePR (const 8) (const 8) (.mk (const 1))
  exact .mk (PrimrecPred.decide (Effective.member fst snd).not)

theorem big {p : Play} (hp : p ∈ v) : p.1 < size v ∧ p.2.1 < size v := by
  unfold size
  induction v with
  | nil => contradiction
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hp with rfl|h
    · omega
    · have := ih h
      omega

theorem wt (x y : Fin (size v)) : (game v).toGame.w x y = 1 := by
  change ((dense (size v) (size v) 8 8 (fun _ => 1) (accept v)).weight x y : ℝ) = 1
  rw [dense_weight,Nat.cast_one]

theorem total : (game v).toGame.total = (size v : ℝ) ^ 2 := by
  change (∑ x : Fin (size v), ∑ y : Fin (size v), (game v).toGame.w x y) = _
  simp only [wt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,pow_two]

theorem pos : 0 < (game v).toGame.total := by
  rw [total,size]
  positivity

abbrev P := MIPStar.Corr (Fin (size v)) (Fin (size v)) (Fin 8) (Fin 8)

def cell (p : P v) (x y : Fin (size v)) (a b : Fin 8) :=
  if (game v).toGame.V x y a b then 0 else p x y a b

theorem cell_eq (p : P v) (x y : Fin (size v)) (a b : Fin 8) :
    cell v p x y a b = if (x.val,y.val,a.val,b.val) ∈ v then p x y a b else 0 := by
  have hv : (game v).toGame.V x y a b = accept v (x,y,a,b) :=
    dense_accept (fun _ => 1) (accept v) x y a b
  rw [cell,hv]
  simp [accept,ite_not]

theorem sum_cells (p : P v) (hp : p.IsProb) :
    (∑ x, ∑ y, ∑ a, ∑ b, cell v p x y a b) =
      (game v).toGame.total * (1 - (game v).toGame.winProb p) := by
  let G := (game v).toGame
  have row (x y : Fin (size v)) :
      G.μ x y * ∑ a, ∑ b, cell v p x y a b = G.μ x y -
      G.μ x y * ∑ a : Fin 8, ∑ b : Fin 8, if G.V x y a b then p x y a b else 0 := by
    rw [← mul_one_sub,← hp.2 x y,
      ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by unfold cell G; split <;> simp
  have eq : 1 - G.winProb p = ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b, cell v p x y a b := by
    simp only [row,sum_sub_distrib,G.sum_μ (pos v).ne',Game.winProb]
    rfl
  change _ = G.total * (1 - G.winProb p)
  rw [eq]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, Game.μ, show G.w x y = 1 from wt v x y,
    mul_one_div_cancel (pos v).ne',one_mul]

theorem entry (p : P v) (hp : p.IsProb) (x y : Fin (size v)) (a b : Fin 8)
    (h : (x.val,y.val,a.val,b.val) ∈ v) :
    p x y a b ≤ (size v : ℝ)^2 * (1 - (game v).toGame.winProb p) := by
  have nn i j s t : 0 ≤ cell v p i j s t := by
    unfold cell
    split
    · exact le_rfl
    · exact hp.1 _ _ _ _
  have n₁ i j s : 0 ≤ ∑ t, cell v p i j s t := sum_nonneg fun t _ => nn i j s t
  have n₂ i j : 0 ≤ ∑ s, ∑ t, cell v p i j s t := sum_nonneg fun s _ => n₁ i j s
  have n₃ i : 0 ≤ ∑ j, ∑ s, ∑ t, cell v p i j s t := sum_nonneg fun j _ => n₂ i j
  rw [← total,← sum_cells _ _ hp]
  refine le_trans ?_ (single_le_sum (fun i _ => n₃ i) (mem_univ x))
  refine le_trans ?_ (single_le_sum (fun j _ => n₂ x j) (mem_univ y))
  refine le_trans ?_ (single_le_sum (fun s _ => n₁ x y s) (mem_univ a))
  refine le_trans ?_ (single_le_sum (fun t _ => nn x y a t) (mem_univ b))
  rw [cell_eq,if_pos h]

theorem win (p : P v) (hp : p.IsProb)
    (zero : ∀ (x y : Fin (size v)) (a b : Fin 8), (x.val,y.val,a.val,b.val) ∈ v → p x y a b = 0) :
    (game v).toGame.winProb p = 1 := by
  have h := sum_cells v p hp
  have hz (x y a b) : cell v p x y a b = 0 := by
    rw [cell_eq]
    split
    · next h => exact zero _ _ _ _ h
    · rfl
  simp only [hz,sum_const_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (pos v).ne')).symm

end FiniteModules.Grid
