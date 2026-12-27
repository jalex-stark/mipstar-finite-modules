import FiniteModules.Printing
import Support.WireWords

/-! Use a list over a fixed finite alphabet. Add the equation 1 = 1 at
the front, so the sampling law and all its conditional weights are
positive even if all application lists are empty. -/
noncomputable section
namespace FiniteModules.Packet
open Gadget Primrec Wire
variable {L : Type}

def termEquiv (L : Type) : Term L ≃ Option (L ⊕ L) where
  toFun
    | .id => none
    | .label x => some (.inl x)
    | .inv x => some (.inr x)
  invFun
    | none => .id
    | some (.inl x) => .label x
    | some (.inr x) => .inv x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _|(_|_) <;> rfl

instance [Fintype L] : Fintype (Term L) := Fintype.ofEquiv _ (termEquiv L).symm
instance [Fintype L] : Primcodable (Term L) := finiteCoding _

abbrev Eqn (L : Type) := Word.Equality L
abbrev File (L : Type) := List (Eqn L)

def eqEquiv (L : Type) : Eqn L ≃ Bool × List (Term L) × List (Term L) where
  toFun e := (e.neg,e.lhs,e.rhs)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype L] : Primcodable (Word.Equality L) := Primcodable.ofEquiv _ (eqEquiv L)

def blank : Eqn L := ⟨false,[],[]⟩
def full (l : File L) := blank :: l
abbrev Idx (l : File L) := Fin (full l).length
def read (l : File L) (i : Idx l) := (full l)[i.val]

def letters (e : Eqn L) := e.lhs ++ e.rhs.reverse.map Word.invert
def width (l : File L) := ((full l).map (fun e => (letters e).length)).sum

lemma fits (l : File L) : Words.width (read l) (width l) := by
  intro i
  rw [← Chain.equality_length (read l) i]
  change (letters ((full l)[i.val])).length ≤ _
  have low (u : File L) (e : Eqn L) (h : e ∈ u) :
      (letters e).length ≤ (u.map (fun a => (letters a).length)).sum := by
    induction u with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_add_right _ _
      · exact (ih h).trans (Nat.le_add_left _ _)
  exact low (full l) _ (List.getElem_mem _)

theorem read_mem (l : File L) (i : Idx l) : read l i = blank ∨ read l i ∈ l :=
  List.mem_cons.mp (List.getElem_mem _)

theorem occurs (l : File L) {e : Eqn L} (h : e ∈ l) : ∃ i, read l i = e := by
  obtain ⟨i,hi,r⟩ := List.getElem_of_mem (show e ∈ full l from List.mem_cons_of_mem _ h)
  exact ⟨⟨i,hi⟩,r⟩

def law (l : File L) : Law (Idx l) where
  μ _ := 1 / ((full l).length : ℝ)
  nn _ := by positivity
  total := by
    have h : 0 < ((full l).length : ℝ) := by simp [full]; positivity
    simp [nsmul_eq_mul,mul_inv_cancel₀ h.ne']

theorem law_pos (l : File L) (i : Idx l) : 0 < (law l).μ i := by
  change 0 < 1 / ((full l).length : ℝ)
  exact one_div_pos.mpr (by simp [full]; positivity)

theorem ticket_pos (l : File L) (t : Draw (Words.binary (read l))) :
    0 < (Words.compile (read l) (law l)).μ t :=
  div_pos (Chain.sample_pos _ _ (law_pos l) t.1) (hasTicket _ t.1)

section Effective
variable [Fintype L] {X : Type} [Primcodable X]
lemma eqPR {n : X → Bool} {x y : X → List (Term L)}
    (hn : Primrec n) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun i => (⟨n i,x i,y i⟩ : Eqn L)) :=
  (Primrec.of_equiv_iff (eqEquiv L)).mp (hn.pair (hx.pair hy))

lemma fields : Primrec (eqEquiv L) := Primrec.of_equiv
lemma negPR : Primrec (@Word.Equality.neg L) := (fst.comp fields).of_eq fun _ => rfl
lemma lhsPR : Primrec (@Word.Equality.lhs L) :=
  (fst.comp (snd.comp fields)).of_eq fun _ => rfl
lemma rhsPR : Primrec (@Word.Equality.rhs L) :=
  (snd.comp (snd.comp fields)).of_eq fun _ => rfl
lemma fullPR : Primrec (@full L) := list_cons.comp (const blank) .id
lemma lettersPR : Primrec (@letters L) :=
  list_append.comp lhsPR ((Printing.map_fixed Word.invert).comp (list_reverse.comp rhsPR))
theorem widthPR : Primrec (@width L) :=
  Effective.listSum (list_map (g := fun _ (e : Eqn L) => (letters e).length) fullPR
    (.mk (list_length.comp (lettersPR.comp snd))))
end Effective

end FiniteModules.Packet
