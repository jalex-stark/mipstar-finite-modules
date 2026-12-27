import Support.Sec5.Linearize
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Lattice

/-! A finite saturated language yields a finite pointed action, hence
a detecting module via the existing linearization. A state remembers the
left contexts of one word. Every nonempty state has a representative which
is a suffix of an accepted word. This avoids any assumption on the size
of the alphabet or the presentation. -/
noncomputable section
namespace ClockLang
open Sec5
variable {S Λ : Type} (eqs : Λ → List S × Option (List S)) (L : Set (List S))

def Closed : Prop :=
  ∀ l x y, x ++ (eqs l).1 ++ y ∈ L ↔ ∃ v, (eqs l).2 = some v ∧ x ++ v ++ y ∈ L

def residual (w : List S) : Set (List S) := {x | x ++ w ∈ L}

def states : Set (Set (List S)) := insert ∅ (Set.range (residual L))

abbrev State := ↥(states L)

def dead : State L := ⟨∅, Set.mem_insert _ _⟩

def fromWord (w : List S) : State L :=
  ⟨residual L w,Set.mem_insert_of_mem _ (Set.mem_range_self _)⟩

theorem cases_state (q : State L) : q = dead L ∨ ∃ w, q = fromWord L w := by
  rcases q.property with h|⟨w,h⟩
  · exact .inl (Subtype.ext h)
  · exact .inr ⟨w,Subtype.ext h.symm⟩

theorem finite (fin : L.Finite) : Finite (State L) := by
  classical
  let tails := fun w : List S => (w.tails.toFinset : Set (List S))
  have hf : (⋃ w ∈ L, tails w).Finite :=
    fin.biUnion fun w _ => Finset.finite_toSet _
  have hs : (states L).Finite := by
    refine ((hf.image (residual L)).insert ∅).subset ?_
    rintro q (h|⟨w,rfl⟩)
    · exact Or.inl h
    by_cases h : (residual L w).Nonempty
    · obtain ⟨x,hx⟩ := h
      change x ++ w ∈ L at hx
      refine Or.inr ⟨w, Set.mem_biUnion hx ?_,rfl⟩
      change w ∈ ((x ++ w).tails.toFinset : Finset (List S))
      exact List.mem_toFinset.mpr ((List.mem_tails _ _).mpr ⟨x,rfl⟩)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)
  exact hs.to_subtype

def move (s : S) (q : State L) : State L :=
  ⟨{x | x ++ [s] ∈ q.val}, by
    rcases cases_state L q with rfl|⟨w,rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨s :: w, ?_⟩
      ext x
      change x ++ (s :: w) ∈ L ↔ x ++ [s] ++ w ∈ L
      simp⟩

@[simp] theorem fixed (s : S) : move L s (dead L) = dead L := rfl

theorem on_word (s : S) (w : List S) : move L s (fromWord L w) = fromWord L (s::w) := by
  apply Subtype.ext
  ext x
  change x ++ [s] ++ w ∈ L ↔ x ++ (s :: w) ∈ L
  simp

theorem eval_word (u w : List S) :
    Sec5.eval (move L) u (fromWord L w) = fromWord L (u ++ w) := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    change move L s (Sec5.eval (move L) u _) = _
    rw [ih,on_word]
    rfl

theorem eval_dead (w : List S) : Sec5.eval (move L) w (dead L) = dead L := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change move L s (Sec5.eval (move L) w _) = _
    rw [ih,fixed]

theorem satisfies (closed : Closed eqs L) : Satisfies (move L) (dead L) eqs := by
  refine ⟨fixed L,fun l q => ?_⟩
  rcases cases_state L q with rfl|⟨w,rfl⟩
  · cases (eqs l).2 <;> simp [Sec5.rhs,eval_dead]
  rw [eval_word]
  cases h : (eqs l).2 with
  | none =>
    apply Subtype.ext
    ext x
    change x ++ ((eqs l).1 ++ w) ∈ L ↔ False
    simpa [h] using closed l x w
  | some v =>
    rw [Sec5.rhs,eval_word]
    apply Subtype.ext
    ext x
    change x ++ ((eqs l).1 ++ w) ∈ L ↔ x ++ (v ++ w) ∈ L
    simpa [h] using closed l x w

theorem detect (fin : L.Finite) (closed : Closed eqs L) (W : List S) (hw : W ∈ L) :
    Sec5.Linearize.ModuleDetected eqs W := by
  apply Linearize.to_module
  refine ⟨State L,finite L fin,move L,dead L,satisfies eqs L closed,fromWord L [],?_⟩
  rw [eval_word,List.append_nil]
  intro he
  have h : ([] : List S) ∈ (fromWord L W).val := hw
  rw [he] at h
  exact h

end ClockLang
