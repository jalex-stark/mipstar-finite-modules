import FiniteModules.Clock
import Support.QuotRing

/-! Finite presentation of the actual noncommutative clock ring in the
generality of EJ. Add just one relation over ℤ, forcing 1+1 = 0. -/
noncomputable section
namespace FiniteModules.RingData
open Sec5.Linearize
variable {S O : Type} [Fintype S] (r : O → List S × Option (List S))

def generator (i : Fin (Fintype.card S)) : Presented r :=
  monomial r [(Fintype.equivFin S).symm i]

theorem generated : Subring.closure (Set.range (generator r)) = ⊤ := by
  apply top_unique
  intro x _
  refine Improve.Bit.generators (fun z => z ∈ Subring.closure (Set.range (generator r)))
    (zero_mem _) (one_mem _) ?_ (fun _ _ => add_mem) (fun _ _ => mul_mem) x
  intro s
  exact Subring.subset_closure ⟨Fintype.equivFin S s, by simp [generator]⟩

abbrev Free (S : Type) [Fintype S] := FreeAlgebra ℤ (Fin (Fintype.card S))

def term : List S → Free S
  | [] => 1
  | s :: w => FreeAlgebra.ι ℤ (Fintype.equivFin S s) * term w

def side : Option (List S) → Free S
  | none => 0
  | some w => term w

variable [Fintype O]
abbrev RelIdx (O : Type) [Fintype O] := Fin (Fintype.card (Option O))

def left (j : RelIdx O) : Free S :=
  match (Fintype.equivFin (Option O)).symm j with
  | none => 1 + 1
  | some i => term (r i).1

def right (j : RelIdx O) : Free S :=
  match (Fintype.equivFin (Option O)).symm j with
  | none => 0
  | some i => side (r i).2

def law (x y : Free S) := ∃ j, x = left r j ∧ y = right r j
abbrev Model := RingQuot (law r)
abbrev mk := RingQuot.mkRingHom (law r)

theorem binary : (1:Model r) + 1 = 0 := by
  have e : law r (1+1) 0 :=
    ⟨Fintype.equivFin (Option O) none,by simp [left],by simp [right]⟩
  simpa using RingQuot.mkRingHom_rel e

theorem rel (i : O) : mk r (term (r i).1) = mk r (side (r i).2) := by
  apply RingQuot.mkRingHom_rel
  exact ⟨Fintype.equivFin (Option O) (some i),by simp [left],by simp [right]⟩

def forward := FreeAlgebra.lift ℤ (generator r)

omit [Fintype O] in
lemma forward_term (w : List S) : forward r (term w) = monomial r w := by
  induction w with
  | nil => simp [term,monomial,freeWord]
  | cons s w ih =>
    rw [term,map_mul,ih]
    simp [forward,FreeAlgebra.lift_ι_apply,generator,monomial,freeWord]

omit [Fintype O] [Fintype S] in
lemma two_zero : (1 : Presented r) + 1 = 0 := by
  simpa using congrArg (algebraMap K (Presented r)) (show (1:K)+1=0 by decide)

lemma respects : ∀ ⦃x y⦄, law r x y → forward r x = forward r y := by
  rintro _ _ ⟨j,rfl,rfl⟩
  unfold left right
  cases (Fintype.equivFin (Option O)).symm j with
  | none => simpa using two_zero r
  | some i =>
    have he : equations r (freeWord (r i).1) (freeRhs (r i).2) := ⟨i,rfl,rfl⟩
    have hh := RingQuot.mkAlgHom_rel K he
    change forward r (term (r i).1) = forward r (side (r i).2)
    rw [forward_term]
    cases h : (r i).2 <;> rw [h] at hh
    · simpa [side,monomial,freeRhs] using hh
    · rw [side,forward_term]
      exact hh

def toRing : Model r →+* Presented r :=
  RingQuot.lift ⟨(forward r).toRingHom, respects r⟩

def binaryAlgebra : Algebra K (Model r) :=
  ZMod.algebra' _ (ringChar (Model r)) (ringChar.dvd (by
    change ((2 : ℕ) : Model r) = 0
    simpa [one_add_one_eq_two] using binary r))

section Back
local instance : Algebra K (Model r) := binaryAlgebra r

def backwards := FreeAlgebra.lift K
  (fun s : S => mk r (FreeAlgebra.ι ℤ (Fintype.equivFin S s)))

lemma back_term (w : List S) : backwards r (freeWord w) = mk r (term w) := by
  induction w with
  | nil => simp [freeWord,term]
  | cons s w ih =>
    rw [freeWord,term,map_mul,ih,map_mul]
    simp [backwards]

lemma back_respects : ∀ ⦃x y⦄, equations r x y → backwards r x = backwards r y := by
  rintro _ _ ⟨i,rfl,rfl⟩
  rw [back_term,rel]
  cases (r i).2 <;> simp [freeRhs,side,back_term]

def fromRing : Presented r →+* Model r :=
  (RingQuot.liftAlgHom K ⟨backwards r, back_respects r⟩).toRingHom

lemma from_term (w : List S) : fromRing r (monomial r w) = mk r (term w) := by
  unfold monomial fromRing
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact back_term r w

end Back

lemma to_term (w : List S) : toRing r (mk r (term w)) = monomial r w := by
  rw [toRing,mk,RingQuot.lift_mkRingHom_apply]
  exact forward_term r w

lemma from_to (x : Model r) : fromRing r (toRing r x) = x := by
  obtain ⟨w,rfl⟩ := RingQuot.mkRingHom_surjective (law r) x
  induction w using FreeAlgebra.induction with
  | grade0 k => simp
  | grade1 i =>
    have h := congrArg (fromRing r) (to_term r [(Fintype.equivFin S).symm i])
    rw [from_term] at h
    simpa [mk,term] using h
  | mul a b ha hb => simp only [map_mul,ha,hb]
  | add a b ha hb => simp only [map_add,ha,hb]

lemma to_from (x : Presented r) : toRing r (fromRing r x) = x := by
  refine Improve.Bit.generators (fun y => toRing r (fromRing r y) = y)
    (by simp) (by simp) (fun s => by dsimp only; rw [from_term,to_term]) ?_ ?_ x
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro a b ha hb
    rw [map_mul,map_mul,ha,hb]

theorem finite_presentation : Published.ringFP (Presented r) :=
  ⟨_,_,left r,right r,⟨RingEquiv.ofRingHom (toRing r) (fromRing r)
    (RingHom.ext (to_from r)) (RingHom.ext (from_to r))⟩⟩

end FiniteModules.RingData
