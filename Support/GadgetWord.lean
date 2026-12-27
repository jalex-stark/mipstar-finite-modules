import Support.GadgetEndpoint
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-! Exact signed word compiler. Auxiliary labels are private to a word.
There is one multiplication per letter and one final sign test, even
for the empty word. The original labels stay shared. -/
namespace Gadget
structure Word (L : Type*) where
  neg : Bool
  letters : List (Term L)

namespace Word
variable {L E : Type*} {R : Type*} [Ring R] [StarRing R]

def eval (p : R) (u : L → R) : List (Term L) → R
  | [] => p
  | a::w => a.eval p u * eval p u w

theorem unitary {u : L → R} (hu : ∀ l, IsU (u l)) (w : List (Term L)) :
    IsU (eval 1 u w) := by
  induction w with
  | nil => exact IsU.one
  | cons a w ih =>
    refine IsU.mul ?_ ih
    cases a with
    | id => exact IsU.one
    | label l => exact hu l
    | inv l => exact (hu l).adj

variable (q : E → Word L)

def Holds (p : R) (u : L → R) := ∀ e, eval p u (q e).letters = twist (q e).neg p

abbrev Aux := Σ e, Fin (q e).letters.length
abbrev Label := L ⊕ Aux q
abbrev Index := E ⊕ Aux q

def old : Term L → Term (Label q)
  | .id => .id
  | .label l => .label (.inl l)
  | .inv l => .inv (.inl l)

def site (e : E) (i : ℕ) : Term (Label q) :=
  if h : i < (q e).letters.length then .label (.inr ⟨e,⟨i,h⟩⟩) else .id

def split : Index q → Equation (Label q)
  | .inl e => ⟨(q e).neg,.id,.id,site q e 0⟩
  | .inr ⟨e,i⟩ => ⟨false,old q (q e).letters[i.val],site q e (i.val+1),site q e i.val⟩

def extend (p : R) (u : L → R) : Label q → R :=
  Sum.elim u (fun x => eval p u ((q x.1).letters.drop x.2.val))

theorem extend_unitary {u : L → R} (hu : ∀ l, IsU (u l)) :
    ∀ j, IsU (extend q 1 u j)
  | .inl l => hu l
  | .inr _ => unitary hu _

lemma eval_old (p : R) (v : Label q → R) (a : Term L) :
    (old q a).eval p v = a.eval p (v ∘ Sum.inl) := by cases a <;> rfl

lemma eval_site (p : R) (u : L → R) (e : E) (i : ℕ) :
    (site q e i).eval p (extend q p u) = eval p u ((q e).letters.drop i) := by
  unfold site; split
  · rfl
  · rename_i h
    rw [List.drop_eq_nil_of_le (le_of_not_gt h)]
    rfl

theorem compile {p : R} {u : L → R} (hp : p*p = p) (h : Holds q p u) :
    Solves (split q) p (extend q p u) := by
  rintro (e | ⟨e,i⟩)
  · change p*p = twist (q e).neg ((site q e 0).eval p (extend q p u))
    rw [hp,eval_site,List.drop_zero,h,twist_twice]
  · change (old q (q e).letters[i.val]).eval p (extend q p u) *
      (site q e (i.val+1)).eval p (extend q p u) = (site q e i.val).eval p (extend q p u)
    rw [eval_old,eval_site,eval_site,List.drop_eq_getElem_cons i.isLt]
    rfl

theorem suffix {p : R} {v : Label q → R} (h : Solves (split q) p v) (e : E) (i : ℕ) :
    (site q e i).eval p v = eval p (v ∘ Sum.inl) ((q e).letters.drop i) := by
  by_cases hi : i < (q e).letters.length
  · have g : (old q (q e).letters[i]).eval p v * (site q e (i+1)).eval p v =
        (site q e i).eval p v := h (.inr ⟨e,⟨i,hi⟩⟩)
    rw [← g,eval_old,suffix h e (i+1),List.drop_eq_getElem_cons hi,eval]
  · rw [site,dif_neg hi,List.drop_eq_nil_of_le (le_of_not_gt hi)]
    rfl
termination_by (q e).letters.length - i

theorem extract {p : R} {v : Label q → R} (hp : p*p = p) (h : Solves (split q) p v) :
    Holds q p (v ∘ Sum.inl) := by
  intro e
  have g : p*p = twist (q e).neg ((site q e 0).eval p v) := h (.inl e)
  rw [hp,suffix q h,List.drop_zero] at g
  exact (twist_twice (q e).neg _).symm.trans (congrArg (twist (q e).neg) g.symm)

theorem size [Fintype E] [Fintype L] :
    Fintype.card (Index q) = Fintype.card E + ∑ e, (q e).letters.length ∧
    Fintype.card (Label q) = Fintype.card L + ∑ e, (q e).letters.length := by
  simp [Label,Index,Aux,Fintype.card_sigma]

theorem bounded [Fintype E] [Fintype L] (d : ℕ) (h : ∀ e, (q e).letters.length ≤ d) :
    Fintype.card (Index q) ≤ Fintype.card E * (d+1) ∧
    Fintype.card (Label q) ≤ Fintype.card L + Fintype.card E * d := by
  have g : ∑ e, (q e).letters.length ≤ Fintype.card E * d := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => h e)
  rw [(size q).1,(size q).2,Nat.mul_add,Nat.mul_one,Nat.add_comm (Fintype.card E)]
  exact ⟨Nat.add_le_add_right g _,Nat.add_le_add_left g _⟩

theorem sound {c : Coordinates R} {X : Site → R} {U : Label q → Site → Site → R}
    (torsion : ∀ x : R, x = -x → x = 0) (h : Checks (split q) c X U) :
    ∃ u : L → R, (∀ l, c.p 0 * u l = u l ∧ u l * c.p 0 = u l ∧
      u l * star (u l) = c.p 0 ∧ star (u l) * u l = c.p 0) ∧ Holds q (c.p 0) u := by
  obtain ⟨v,hv,hs⟩ := Gadget.sound torsion h
  exact ⟨v ∘ Sum.inl,fun l => hv (.inl l),extract q (c.idemp 0) hs⟩

open Model
theorem complete {u : L → R} (hu : ∀ l, IsU (u l)) (h : Holds q 1 u) :
    Checks (split q) (Qubit.amplify ((frame R).coordinates total)) (fun s => Qubit.lift (T s))
      (fun l i j => Qubit.lift (slot (extend q 1 u l) i j)) :=
  Gadget.complete (extend_unitary q hu) (compile q (one_mul _) h)

end Word
end Gadget
