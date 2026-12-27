import Support.JointBits
import Support.VanishEndpoint
import Support.PlayGap
import Mathlib.Data.Fintype.Sigma

/-! Finite lists of comparisons. The public question names P are shared.
Each use of a sublist gets disjoint private names. All constructions
preserve the same semantics for PVMs and for limit contexts. -/
noncomputable section
namespace Wire
open Joint

abbrev Bit := A → Bool
abbrev Pin (P : Type) := P × Bit
abbrev Read (V R : Type) := V → Bit → R

structure Code (P : Type) where
  H : Type
  E : Type
  [fh : Fintype H]
  [fe : Fintype E]
  l : E → Pin (P ⊕ H)
  r : E → Pin (P ⊕ H)
attribute [instance] Code.fh Code.fe

variable {P T V R I : Type}

def get (D : Read V R) (p : P → V) (u : Pin P) := D (p u.1) u.2
def send (f : P → T) (u : Pin P) : Pin T := (f u.1,u.2)

lemma read_send (D : Read V R) (q : T → V) (f : P → T) (p : P → V)
    (h : ∀ j, q (f j) = p j) (u : Pin P) : get D q (send f u) = get D p u := by
  simp only [get,send,h]

namespace Code
def Holds (C : Code P) (D : Read V R) (p : P → V) (h : C.H → V) :=
  ∀ e, get D (Sum.elim p h) (C.l e) = get D (Sum.elim p h) (C.r e)

def Pass (C : Code P) (D : Read V R) (p : P → V) := ∃ h, C.Holds D p h

def link (u v : Pin P) : Code P where
  H := Empty
  E := Unit
  l _ := send Sum.inl u
  r _ := send Sum.inl v

def both (C B : Code P) : Code P where
  H := C.H ⊕ B.H
  E := C.E ⊕ B.E
  l := Sum.elim (send (Sum.map id Sum.inl) ∘ C.l) (send (Sum.map id Sum.inr) ∘ B.l)
  r := Sum.elim (send (Sum.map id Sum.inl) ∘ C.r) (send (Sum.map id Sum.inr) ∘ B.r)

def many [Fintype I] (C : I → Code P) : Code P where
  H := Σ i, (C i).H
  E := Σ i, (C i).E
  l e := send (Sum.map id (Sigma.mk e.1)) ((C e.1).l e.2)
  r e := send (Sum.map id (Sigma.mk e.1)) ((C e.1).r e.2)

def hide [Fintype T] (C : Code (P ⊕ T)) : Code P where
  H := T ⊕ C.H
  E := C.E
  l := send (Equiv.sumAssoc P T C.H) ∘ C.l
  r := send (Equiv.sumAssoc P T C.H) ∘ C.r

def rename (g : P → T) (C : Code P) : Code T where
  H := C.H
  E := C.E
  l := send (Sum.map g id) ∘ C.l
  r := send (Sum.map g id) ∘ C.r

variable (D : Read V R) (p : P → V)

theorem pass_link (u v : Pin P) :
    (link u v).Pass D p ↔ get D p u = get D p v := by
  constructor
  · rintro ⟨h,hh⟩; exact hh ()
  · exact fun e => ⟨Empty.elim,fun _ => e⟩

lemma inside {J : Type} (h : T → V) (g : J → T)
    (u : Pin (P ⊕ J)) :
    get D (Sum.elim p h) (send (Sum.map id g) u) =
    get D (Sum.elim p (h ∘ g)) u :=
  read_send D _ _ _ (by rintro (x|x) <;> rfl) _

theorem pass_both (C B : Code P) :
    (both C B).Pass D p ↔ C.Pass D p ∧ B.Pass D p := by
  have key (h : C.H ⊕ B.H → V) :
      (both C B).Holds D p h ↔ C.Holds D p (h ∘ Sum.inl) ∧ B.Holds D p (h ∘ Sum.inr) := by
    unfold Holds
    change (∀ e : C.E ⊕ B.E, _ = _) ↔ _
    rw [Sum.forall]
    simp only [both,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,inside D p]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨⟨_,((key h).mp hh).1⟩,⟨_,((key h).mp hh).2⟩⟩
  · rintro ⟨⟨h,hc⟩,⟨u,hb⟩⟩
    exact ⟨Sum.elim h u,(key _).mpr ⟨hc,hb⟩⟩

theorem pass_many [Fintype I] (C : I → Code P) :
    (many C).Pass D p ↔ ∀ i, (C i).Pass D p := by
  have key (h : (Σ i, (C i).H) → V) :
      (many C).Holds D p h ↔ ∀ i, (C i).Holds D p (fun j => h ⟨i,j⟩) := by
    unfold Holds
    change (∀ e : Σ i, (C i).E, _ = _) ↔ _
    rw [Sigma.forall]
    simp only [many,inside D p,Function.comp_def]
  constructor
  · rintro ⟨h,hh⟩ i
    exact ⟨_,(key h).mp hh i⟩
  · intro he
    choose h hh using he
    exact ⟨fun e => h e.1 e.2,(key _).mpr hh⟩

theorem pass_hide [Fintype T] (C : Code (P ⊕ T)) :
    (hide C).Pass D p ↔ ∃ t : T → V, C.Pass D (Sum.elim p t) := by
  have key (h : T ⊕ C.H → V) :
      (hide C).Holds D p h ↔ C.Holds D (Sum.elim p (h ∘ Sum.inl)) (h ∘ Sum.inr) := by
    have k := read_send D (Sum.elim p h) (Equiv.sumAssoc P T C.H)
      (Sum.elim (Sum.elim p (h ∘ Sum.inl)) (h ∘ Sum.inr)) (by rintro ((_|_)|_) <;> rfl)
    simp only [Holds,hide,Function.comp_apply,k]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨_,_,(key h).mp hh⟩
  · rintro ⟨t,h,hh⟩
    exact ⟨Sum.elim t h,(key _).mpr hh⟩

theorem pass_rename (g : T → P) (C : Code T) :
    (rename g C).Pass D p ↔ C.Pass D (p ∘ g) := by
  unfold Pass
  apply exists_congr
  intro h
  have k := read_send D (Sum.elim p h) (Sum.map g (id : C.H → C.H))
    (Sum.elim (p ∘ g) h) (by rintro (_|_) <;> rfl)
  simp only [Holds,rename,Function.comp_apply,k]

end Code
end Wire
