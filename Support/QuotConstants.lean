import Support.QuotEliminate
import Support.QuotData

/-! The finite multiplication table on the binary constants implies the
constant path equation. To prove this we eliminate the stabilizer of the
base vector by elementary operations avoiding its column. -/
noncomputable section
open Finset Sec5 Sec5.Linearize Sec4.Characters Sec7 Stabilizer
namespace Improve.Bit.Canonical
open Binary
variable {S O : Type} {m : ℕ} {Λ : Type*} {a : Index m} {eqs : O → List S × Option (List S)}
    {rel : Λ → List (Letter m S ⊕ Letter m S)}
    {L : System m (Presented eqs) (GroupOf rel)}

structure Constants (L : System m (Presented eqs) (GroupOf rel)) where
  val : Auto m → GroupOf rel
  one : val (AddEquiv.refl _) = 1
  mul : ∀ g u, val (g.trans u) = val u * val g
  unit : ∀ i j (ij : i ≠ j), val (RankTail.tr i j ij) = L.x i j 1

def mat : List (Pair m) → Auto m
  | [] => AddEquiv.refl _
  | c::w => Binary.row c.property (mat w)

lemma mat_apply (a : Index m) (S : Type) (w : List (Pair m)) :
    mat w (coord a.base) = E a S w := by
  induction w with
  | nil => rfl
  | cons c l ih =>
    change RankTail.transv c.val.1 c.val.2 (mat l _) =
      RankTail.transv c.val.1 c.val.2 (E a S l)
    rw [ih]

theorem Constants.word (t : Constants L) (h : Named L) (a : Index m) (w : List (Pair m)) :
    pos a rel w = t.val (mat w) • base a rel := by
  induction w with
  | nil => rw [pos_nil,mat,t.one,one_smul]
  | cons c l ih =>
    rw [h.next,ih,mat,Binary.row,t.mul,t.unit,mul_smul]

theorem Constants.fixed (t : Constants L) (h : Named L) (a : Index m) (g : Auto m)
    (hg : g (coord a.base) = coord a.base) : t.val g • base a rel = base a rel := by
  let P (u : Auto m) := t.val u • base a rel = base a rel
  apply generate (P := P) (univ.erase a.base) _ _ g
  · intro j hj
    have eq : j = a.base := by simpa using hj
    rw [eq,hg]
  · exact show t.val (AddEquiv.refl _) • base a rel = _ by rw [t.one,one_smul]
  · intro i j ij hj u hu
    change t.val (Binary.row ij u) • base a rel = _ at hu
    rw [Binary.row,t.mul,t.unit,mul_smul] at hu
    have hj' : j ≠ a.base := (mem_erase.mp hj).1
    have fx := h.column a j hj' i ij 1
    exact (MulAction.injective (L.x i j 1)) (hu.trans fx.symm)

theorem Constants.consistent (t : Constants L) (h : Named L) (a : Index m) :
    Consistent a rel := by
  intro w v hw
  have eq : (mat w).trans (mat v).symm (coord a.base) = coord a.base := by
    change (mat v).symm (mat w (coord a.base)) = _
    rw [mat_apply a S,hw,← mat_apply a S,AddEquiv.symm_apply_apply]
  have same := t.fixed h a _ eq
  rw [t.mul,mul_smul] at same
  rw [t.word h,t.word h]
  apply MulAction.injective (t.val (mat v).symm)
  dsimp only
  rw [same,← mul_smul,← t.mul]
  have inv : (mat v).trans (mat v).symm = AddEquiv.refl _ := by
    apply AddEquiv.ext
    intro x
    exact (mat v).symm_apply_apply x
  rw [inv,t.one,one_smul]

end Improve.Bit.Canonical
