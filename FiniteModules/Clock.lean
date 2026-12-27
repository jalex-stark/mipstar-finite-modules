import FiniteModules.Published
import LeanMipstar.Machine.Univ.Turing
import Support.ClockPositive
import Support.ClockNegative

/-! Clock interface. The machine, alphabet and ring relations are independent of the code. -/
noncomputable section
namespace FiniteModules

open Nat.Partrec (Code)
open Sec5.Linearize
open MIPStar.Machine

variable {X Q E : Type} (M : Stack.Machine X Q E)

/-- Fixed letter numbers suffice to express computability on an arbitrary finite alphabet. -/
def Numbered {S : Type} (w : Code → List S) : Prop :=
  ∃ f : S → ℕ, Function.Injective f ∧ Computable (fun c => (w c).map f)

/-- The open compilation lemma. It preserves and reflects halting for one fixed flat
program. No requirement to produce a run or identify the halting inputs. -/
def FlatCompiler : Prop :=
  ∀ U : Flat,
    ∃ (X Q E : Type) (_ : Fintype X) (_ : Fintype Q) (_ : Fintype E)
      (M : Stack.Machine X Q E) (start : Code → Stack.Core X Q),
      Stack.Det M ∧ Numbered (fun c => Stack.input (start c)) ∧
      ∀ c, (∃ n, Univ.HaltsIn U n c) ↔ Stack.Halt M (start c)

theorem detect_iff [Fintype X] [Fintype Q] [Finite E] (det : Stack.Det M)
    (v : Stack.Core X Q) :
    Stack.Halt M v ↔ ModuleDetected (Stack.rel M) (Stack.input v) :=
  ⟨Stack.detection M det v, fun h => by
    by_contra hn
    exact Stack.no_detection M v hn h⟩

theorem universal_clock (compile : FlatCompiler) :
    ∃ (X Q E : Type) (_ : Fintype X) (_ : Fintype Q) (_ : Fintype E)
      (M : Stack.Machine X Q E) (start : Code → Stack.Core X Q),
      Numbered (fun c => Stack.input (start c)) ∧
      ∀ c, (c.eval 0).Dom ↔ ModuleDetected (Stack.rel M) (Stack.input (start c)) := by
  obtain ⟨U,_,hU⟩ := Univ.exists_universal_halting
  obtain ⟨Y,P,D,fy,fp,fd,T,v,det,num,hv⟩ := compile U
  exact ⟨Y,P,D,fy,fp,fd,T,v,num,fun c => (hU c).trans ((hv c).trans (detect_iff T det _))⟩

/-- Both sides vanish under any assignment whose length-two products vanish. -/
def Long {S O : Type} (rel : O → List S × Option (List S)) : Prop :=
  ∀ l, 2 ≤ (rel l).1.length ∧ ∀ w, (rel l).2 = some w → 2 ≤ w.length

theorem clock_long : Long (Stack.rel M) := by
  intro l
  cases l <;> simp [Stack.rel, Stack.swap, Stack.word]
  omega

section Separation

variable {S O : Type} {rel : O → List S × Option (List S)}

abbrev Point (S : Type) := Option (Option S)

def mark (s : S) : Point S → Point S
  | some none => some (some s)
  | _ => none

lemma mark_zero (w : List S) (x : Point S) (h : 2 ≤ w.length) : Sec5.eval mark w x = none := by
  obtain _ | ⟨s,_ | ⟨t,w⟩⟩ := w
  · simp at h
  · simp at h
  change mark s (mark t (Sec5.eval mark w x)) = none
  cases Sec5.eval mark w x with
  | none => rfl
  | some a => cases a <;> rfl

lemma marked (h : Long rel) : Sec5.Satisfies mark (none : Point S) rel := by
  refine ⟨fun _ => rfl, fun l x => ?_⟩
  rw [mark_zero _ _ (h l).1]
  unfold Sec5.rhs
  cases he : (rel l).2 with
  | none => rfl
  | some w => exact (mark_zero w x ((h l).2 w he)).symm

def coefficient (rel : O → List S × Option (List S)) (s : Option S) :=
  monomial rel s.toList

def tag (s : Option S) : {x : Point S // x ≠ none} := ⟨some s, by simp⟩

lemma read_coefficient (h : Long rel) (s : Option S) :
    representation (marked h) (coefficient rel s) (vec none (some none)) =
      Finsupp.single (tag s) 1 := by
  rw [coefficient, representation_vec, ← vec_point]
  cases s <;> rfl

/-- All generator names and the unit are distinct and nonzero in the actual clock ring.
This is needed to evaluate the size of a *set* of roots. -/
theorem separated (h : Long rel) :
    Function.Injective (coefficient rel) ∧ ∀ s, coefficient rel s ≠ 0 := by
  classical
  constructor
  · intro a b hab
    have he := read_coefficient h a
    rw [hab, read_coefficient h b] at he
    by_contra ne
    have ht : tag a ≠ tag b := fun eq => ne (Option.some.inj (congrArg Subtype.val eq))
    have he' := DFunLike.congr_fun he (tag b)
    simp [Ne.symm ht] at he'
  · intro a ha
    have he := read_coefficient h a
    rw [ha,map_zero] at he
    have he' := DFunLike.congr_fun he (tag a)
    simp at he'

theorem nontrivial_ring (h : Long rel) : Nontrivial (Presented rel) :=
  ⟨⟨_, _, (separated h).2 none⟩⟩

end Separation

end FiniteModules
