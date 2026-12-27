import FiniteModules.Alphabet
import FiniteModules.Verifier

/-! One list, over the same alphabet for every word. A suffix contributes
a sign for every vector, including zero. A nonempty suffix contributes
exactly one adjacent row for each coordinate. -/
noncomputable section
namespace FiniteModules.Checks
open Sec4.Characters Improve.Bit.Canonical Gadget
variable {m : ℕ} {S H X : Type}
abbrev Rule (m : ℕ) (S H : Type) := Packet.Eqn (Alphabet m S H)
abbrev Rules (m : ℕ) (S H : Type) := Packet.File (Alphabet m S H)

def eqn (x y : Text m S H) : Rule m S H := ⟨false,x,y⟩
def batch [Fintype X] (q : X → Rule m S H) := Finset.univ.toList.map q

variable (D : Layout m S H)

def auxRel (i : Fin D.hCount) := eqn ((D.aux i).map aux) ([] : Text m S H)
def ambRel (i : Fin D.lCount) := eqn ((D.ambient i).map gen) ([] : Text m S H)
def normRel (p : Symbols m S × (H ⊕ H)) : Rule m S H :=
  eqn [Word.invert (gen p.1),aux p.2,gen p.1] ((D.conjugate p.1 p.2).map aux)

def fixed [Fintype S] [Fintype H] := batch (auxRel D) ++ batch (normRel D) ++ batch (ambRel D)

variable (v : List S)
def commute (p : V m × (H ⊕ H)) :=
  eqn (sign D v p.1 ++ [aux p.2]) (aux p.2 :: sign D v p.1)
def square (i : V m) := eqn (sign D v i ++ sign D v i) []
def addition (p : V m × V m) :=
  eqn (sign D v (p.1+p.2)) (sign D v p.1 ++ sign D v p.2)
def constant (p : Pair m × V m) :=
  let t := test S D.a
  eqn (act (gen (t.constant p.1)) (sign D v p.2)) (sign D v (t.action p.1 p.2))
def stabilize (p : Base S D.a.base) :=
  let t := test S D.a
  eqn (act (gen (t.stab p)) (sign D v t.first)) (sign D v t.first)
def row (s : S) (i : Fin m) :=
  let t := test S D.a
  let d := (s,i)
  eqn (act (gen (t.root d)) (sign D v (t.col d)))
    (sign D (s::v) (t.row d) ++ sign D v (t.col d))

def adjacentRules : List S → Rules m S H
  | [] => []
  | s::u => batch (row D u s)

def moving [Fintype S] [Fintype H] :=
  batch (commute D v) ++ batch (square D v) ++ batch (addition D v) ++
    batch (constant D v) ++ batch (stabilize D v) ++ adjacentRules D v

def anti : Rule m S H :=
  let z := sign D v (test S D.a).first
  ⟨true, act flip z, z⟩

variable [Fintype S] [Fintype H]
def file := anti D v :: (fixed D ++ v.tails.flatMap (fun u => moving D u))

omit [Fintype S] [Fintype H] in
lemma member [Fintype X] (q : X → Rule m S H) (x : X) : q x ∈ batch q :=
  List.mem_map.mpr ⟨x,by simp,rfl⟩

theorem square_mem (w : List S) (p : Pos w) (i : V m) :
    square D p.val i ∈ file D w := by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨p.val,by rw [List.mem_tails]; exact p.property,?_⟩
  simp only [moving,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr (member (square D p.val) i)))))

def reserve (w : List S) :=
  (w.length+1) * Fintype.card (V m) + (w.length+1) + Packet.volume (file D w)

section Semantics
omit [Fintype S] [Fintype H]
variable (R : Rule m S H → Prop)

def OK (l : Rules m S H) := ∀ x ∈ l, R x

lemma batch_iff [Fintype X] (q : X → Rule m S H) : OK R (batch q) ↔ ∀ i, R (q i) := by
  simp [OK,batch]

lemma both (l k : Rules m S H) : OK R (l ++ k) ↔ OK R l ∧ OK R k := by
  simp [OK,or_imp,forall_and]

lemma local_iff [Fintype S] [Fintype H] (w : List S) :
    OK R (file D w) ↔
    R (anti D w) ∧ (∀ i, R (auxRel D i)) ∧ (∀ p, R (normRel D p)) ∧
      (∀ i, R (ambRel D i)) ∧ ∀ v, v <:+ w →
      (∀ p, R (commute D v p)) ∧ (∀ i, R (square D v i)) ∧
      (∀ p, R (addition D v p)) ∧ (∀ p, R (constant D v p)) ∧
      (∀ b, R (stabilize D v b)) ∧ OK R (adjacentRules D v) := by
  have cons (x) (l : Rules m S H) : OK R (x::l) ↔ R x ∧ OK R l := by simp [OK]
  have flat : OK R (w.tails.flatMap fun u => moving D u) ↔
      ∀ v, v <:+ w → OK R (moving D v) := by
    constructor
    · intro h v hv x hx
      exact h x (List.mem_flatMap.mpr ⟨v,by rw [List.mem_tails]; exact hv,hx⟩)
    · intro h x hx
      obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
      rw [List.mem_tails] at hv
      exact h v hv x hx
  rw [file,cons,both,flat]
  simp only [both,fixed,moving,batch_iff,and_assoc]
end Semantics

end FiniteModules.Checks
