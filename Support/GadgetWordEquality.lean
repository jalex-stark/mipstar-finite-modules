import Support.GadgetWord

/-! Signed equality of two arbitrary words reduces to a single signed
word in both directions, including in a nonunital corner. -/
namespace Gadget.Word
variable {L E : Type*} {R : Type*} [Ring R] [StarRing R]

structure Corner (p u : R) : Prop where
  left : p*u=u
  right : u*p=u
  first : u*star u=p
  second : star u*u=p

namespace Corner
variable {p u v : R}
theorem adj (h : Corner p u) (e : star p = p) : Corner p (star u) := by
  refine ⟨?_,?_,by rw [star_star,h.second],by rw [star_star,h.first]⟩
  · simpa only [star_mul,e] using congrArg star h.right
  · simpa only [star_mul,e] using congrArg star h.left

theorem mul (h : Corner p u) (g : Corner p v) : Corner p (u*v) :=
  ⟨by rw [← mul_assoc,h.left], by rw [mul_assoc,g.right],
   by rw [star_mul,mul_assoc,← mul_assoc v,g.first,← mul_assoc,h.right,h.first],
   by rw [star_mul,mul_assoc,← mul_assoc (star u),h.second,g.left,g.second]⟩

theorem of_unitary (h : IsU u) : Corner 1 u :=
  ⟨one_mul _,mul_one _,h.right,h.left⟩
end Corner

def invert : Term L → Term L
  | .label l => .inv l
  | .inv l => .label l
  | .id => .id

structure InCorner (p : R) (u : L → R) : Prop where
  sq : p*p=p
  sa : star p=p
  values : ∀ l, Corner p (u l)

namespace InCorner
variable {p : R} {u : L → R} (h : InCorner p u)
include h

lemma base : Corner p p := ⟨h.sq,h.sq,by rw [h.sa,h.sq],by rw [h.sa,h.sq]⟩

lemma atom (a : Term L) : Corner p (a.eval p u) := by
  cases a with
  | id => exact h.base
  | label l => exact h.values l
  | inv l => exact (h.values l).adj h.sa

lemma closed (w : List (Term L)) : Corner p (eval p u w) := by
  induction w with
  | nil => exact h.base
  | cons a w ih => exact (h.atom a).mul ih

lemma append (w v : List (Term L)) :
    eval p u (w ++ v) = eval p u w * eval p u v := by
  induction w with
  | nil => exact (h.closed v).left.symm
  | cons a w ih => rw [List.cons_append,eval,eval,ih,mul_assoc]

lemma reversed (w : List (Term L)) :
    eval p u (w.reverse.map invert) = star (eval p u w) := by
  induction w with
  | nil => exact h.sa.symm
  | cons a w ih =>
    have e : (invert a).eval p u = star (a.eval p u) := by
      cases a <;> simp [invert,Term.eval,h.sa]
    rw [List.reverse_cons,List.map_append,h.append,ih,List.map_singleton,
      eval,eval,(h.atom (invert a)).right,e,eval,star_mul]

theorem iff_equal (n : Bool) (w v : List (Term L)) :
    eval p u (w ++ v.reverse.map invert) = twist n p ↔ eval p u w = twist n (eval p u v) := by
  rw [h.append,h.reversed]
  constructor
  · intro e
    have g := congrArg (· * eval p u v) e
    dsimp only at g
    rwa [mul_assoc,(h.closed v).second,(h.closed w).right,twist_mul,(h.closed v).left] at g
  · intro e
    rw [e,twist_mul,(h.closed v).first]
end InCorner

structure Equality (L : Type*) where
  neg : Bool
  lhs : List (Term L)
  rhs : List (Term L)

namespace Equality
variable (q : E → Equality L)

def toWord (e : E) : Word L :=
  ⟨(q e).neg,(q e).lhs ++ (q e).rhs.reverse.map invert⟩

def Valid (p : R) (u : L → R) :=
  ∀ e, eval p u (q e).lhs = twist (q e).neg (eval p u (q e).rhs)

theorem sound {c : Coordinates R} {X : Site → R} {U : Label (toWord q) → Site → Site → R}
    (torsion : ∀ x : R, x = -x → x = 0) (h : Checks (split (toWord q)) c X U) :
    ∃ u : L → R, InCorner (c.p 0) u ∧ Valid q (c.p 0) u := by
  obtain ⟨u,hu,he⟩ := Word.sound (toWord q) torsion h
  have g : InCorner (c.p 0) u := ⟨c.idemp _,c.sa _,fun l =>
    ⟨(hu l).1,(hu l).2.1,(hu l).2.2.1,(hu l).2.2.2⟩⟩
  exact ⟨u,g,fun e => (g.iff_equal _ _ _).mp (he e)⟩

open Model
theorem complete {u : L → R} (hu : ∀ l, IsU (u l)) (h : Valid q 1 u) :
    Checks (split (toWord q)) (Qubit.amplify ((frame R).coordinates total)) (fun s => Qubit.lift (T s))
      (fun l i j => Qubit.lift (slot (extend (toWord q) 1 u l) i j)) := by
  have g : InCorner 1 u := ⟨one_mul _,star_one _,fun l => Corner.of_unitary (hu l)⟩
  exact Word.complete (toWord q) hu (fun e => (g.iff_equal _ _ _).mpr (h e))

theorem counts [Fintype E] [Fintype L] :
    Fintype.card (Index (toWord q)) = Fintype.card E + ∑ e, ((q e).lhs.length+(q e).rhs.length) ∧
    Fintype.card (Label (toWord q)) = Fintype.card L + ∑ e, ((q e).lhs.length+(q e).rhs.length) := by
  simpa only [toWord,List.length_append,List.length_map,List.length_reverse] using size (toWord q)

end Equality
end Gadget.Word
