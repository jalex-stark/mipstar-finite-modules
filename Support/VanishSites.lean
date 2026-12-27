import Support.VanishBits
import Support.GadgetWordEquality

/-! The four-block decomposition comes from one coordinate question.
Its predicate for the union of two blocks supplies the edge mask. -/
noncomputable section
namespace Vanish.Context
open Filter Gadget Finset
variable {ι A : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}

theorem empty (c : Context f d A) : c.proj (fun _ => false) = 0 := by
  apply cancel
  rw [c.twice,c.constant]
  simp [twist]

theorem full (c : Context f d A) : c.proj (fun _ => true) = 1 := by
  apply cancel
  rw [c.twice,c.constant]
  simp [twist]

variable (c : Context f d A) (v : A → Site)
def member (i : Site) (a : A) := decide (v a = i)
def axis (b : Bool) (a : A) := decide (bit b (v a) ≠ 0)

theorem distinct {i j : Site} (h : i ≠ j) (x : A) (e : member v i x = true) :
    member v j x = false := by
  have g : v x = i := of_decide_eq_true e
  simp [member,g,h]

lemma mass (S : Finset Site) :
    (∑ i ∈ S, c.proj (member v i)) = c.proj (fun x => decide (v x ∈ S)) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,notMem_empty,decide_false]; exact c.empty.symm
  | @insert i S hi ih =>
    rw [sum_insert hi,ih,← c.union]
    · congr 1; funext a; simp [member]
    · intro x h
      have g : v x = i := of_decide_eq_true h
      simp [g,hi]

def coordinates : Coordinates (Limit f d) where
  p i := c.proj (member v i)
  Z b := c.val (axis v b)
  sa _ := c.selfAdj _
  idemp _ := c.idemp _
  orth _ _ h := c.disjoint _ _ (distinct v h)
  total := by simpa using (c.mass v univ).trans (by simp [c.full] :
    c.proj (fun x => decide (v x ∈ (univ : Finset Site))) = 1)
  obs b := c.hermitian _
  eigen b i := by
    change _ = pol (bit b i) _
    unfold pol
    split
    · rename_i h
      have e := c.off (member v i) (axis v b) (fun x g => by
        have hx : v x = i := of_decide_eq_true g
        simp [axis,hx,h])
      simpa only [star_mul,c.selfAdj,(c.hermitian _).sa] using congrArg star e
    · rename_i h
      have e := c.on (member v i) (axis v b) (fun x g => by
        have hx : v x = i := of_decide_eq_true g
        simp [axis,hx,h])
      simpa only [star_mul,c.selfAdj,(c.hermitian _).sa,star_neg] using congrArg star e

def pair (i j : Site) (a : A) := member v i a || member v j a

theorem compare_pair (l r : Context f d A) {i j : Site} (h : i ≠ j)
    (s a t b : A → Bool)
    (hl : l.val s = c.val (pair v i j)) (hr : r.val t = c.val (pair v i j))
    (he : l.val (select s a) = r.val (select t b)) :
    ((c.coordinates v).p i + (c.coordinates v).p j) * l.val a =
      ((c.coordinates v).p i + (c.coordinates v).p j) * r.val b := by
  refine edge l r s a t b _ (hl.trans hr.symm) ?_ he
  have e := c.twice (pair v i j)
  unfold pair at e
  rw [c.union _ _ (distinct v h)] at e
  rw [hl]
  exact e

end Vanish.Context
