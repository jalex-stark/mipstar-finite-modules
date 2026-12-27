import Support.GadgetFrame
import Support.GadgetQubit

/-! Coordinates as a four-outcome joint measurement. Its eigenvalue
laws and the two matching tests force exactly the required permutation
of its four projections. No division in the ring is needed. -/
namespace Gadget
open Finset
abbrev Bit := ZMod 2

variable {R : Type*} [Ring R]
def pol (b : Bit) (a : R) := if b=0 then a else -a

lemma binary (b : Bit) : b=0 ∨ b=1 := (by decide : ∀ x : Bit, x=0 ∨ x=1) b
lemma pol_add (b c : Bit) (a : R) : pol (b+c) a = pol b (pol c a) := by
  rcases binary b with rfl|rfl <;> rcases binary c with rfl|rfl <;>
    simp [pol,show (1:Bit)+1=0 by decide]
lemma pol_mul (b : Bit) (a x : R) : pol b a * x = pol b (a*x) := by
  unfold pol; split <;> simp
lemma mul_pol (b : Bit) (a x : R) : a * pol b x = pol b (a*x) := by
  unfold pol; split <;> simp

variable [StarRing R]
def Test (b : Bit) (A F : R) := if b=0 then Commute A F else Square A F

theorem Test.eq {b : Bit} {A F : R} (h : Test b A F) :
    A*F = pol b (F*A) := by
  unfold Test at h
  unfold pol
  split at h
  · rw [if_pos (by assumption),h.eq]
  · rw [if_neg (by assumption),h.anti]

theorem test_lift {b : Bit} {A F : R} (ha : Obs A) (hf : Obs F)
    (h : A*F = pol b (F*A)) : Test b (Qubit.lift A) (Qubit.lift F) := by
  unfold Test
  unfold pol at h
  split
  · unfold Commute SemiconjBy
    rw [← Qubit.lift_mul,← Qubit.lift_mul,h,if_pos (by assumption)]
  · exact (Qubit.square_iff ha hf).mpr (by rwa [if_neg (by assumption)] at h)

structure Coordinates (R : Type*) [Ring R] [StarRing R] where
  p : Site → R
  Z : Bool → R
  sa : ∀ i, star (p i) = p i
  idemp : ∀ i, p i * p i = p i
  orth : ∀ i j, i ≠ j → p i * p j = 0
  total : ∑ i, p i = 1
  obs : ∀ b, Obs (Z b)
  eigen : ∀ b i, Z b * p i = pol (if b then i.2 else i.1) (p i)

def bit (b : Bool) (i : Site) : Bit := if b then i.2 else i.1
lemma bit_add (b : Bool) (s i : Site) : bit b (s+i) = bit b s + bit b i := by
  cases b <;> rfl

namespace Coordinates
variable (c : Coordinates R)
def MatchTest (s : Site) (F : R) : Prop := Obs F ∧ ∀ b, Test (bit b s) (c.Z b) F
def Relation (s : Site) (F : R) : Prop := Obs F ∧ ∀ b, c.Z b * F = pol (bit b s) (F*c.Z b)

lemma test_relation {s : Site} {F : R} (h : c.MatchTest s F) : c.Relation s F :=
  ⟨h.1,fun b => (h.2 b).eq⟩

lemma right_eigen (b : Bool) (i : Site) : c.p i * c.Z b = pol (bit b i) (c.p i) := by
  have h := congrArg star (c.eigen b i)
  simp only [star_mul,c.sa,(c.obs _).sa,pol,apply_ite star,star_neg,bit] at h ⊢
  exact h

variable (torsion : ∀ x : R, x = -x → x = 0)
include torsion

theorem support {D : R} {i : Site} (e : ∀ b, c.Z b * D = pol (bit b i) D) :
    c.p i * D = D := by
  have z (j : Site) (h : j ≠ i) : c.p j * D = 0 := by
    obtain ⟨b,hb⟩ : ∃ b, bit b j ≠ bit b i := by
      by_contra! he
      exact h (Prod.ext (he false) (he true))
    have g : pol (bit b j) (c.p j * D) = pol (bit b i) (c.p j * D) := by
      rw [← pol_mul,← c.right_eigen,mul_assoc,e,mul_pol]
    apply torsion
    rcases binary (bit b j) with ej|ej <;> rcases binary (bit b i) with ei|ei <;>
      simp [ej,ei,pol] at hb g <;> first | exact g | exact g.symm
  calc
    c.p i * D = ∑ j, c.p j * D :=
      (sum_eq_single i (fun j _ h => z j h) (by simp)).symm
    _ = D := by rw [← sum_mul,c.total,one_mul]

theorem shift_of_relation {s : Site} {F : R} (h : c.Relation s F) (i : Site) :
    F * c.p i = c.p (s+i) * F := by
  have e (t : Site) : c.p (s+t) * (F * c.p t) = F * c.p t := by
    apply c.support torsion
    intro b
    rw [← mul_assoc,h.2,pol_mul,mul_assoc,c.eigen,mul_pol,bit_add,pol_add]
    rfl
  have g := congrArg star (e (s+i))
  rw [← add_assoc,twice,zero_add,star_mul,star_mul,c.sa,c.sa,h.1.sa] at g
  rw [← e i,← mul_assoc,g]

theorem shift {s : Site} {F : R} (h : c.MatchTest s F) (i : Site) :
    F * c.p i = c.p (s+i) * F :=
  c.shift_of_relation torsion (c.test_relation h) i

end Coordinates
end Gadget
