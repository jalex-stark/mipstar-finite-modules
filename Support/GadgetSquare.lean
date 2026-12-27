import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.ZMod.Basic

/-! The six commuting lines of the magic square, in a general star ring.
No trace, finite-dimensionality or characteristic assumption is used. -/
namespace Gadget
variable {R : Type*} [Ring R] {a b c d : R}

def twist (n : Bool) (x : R) : R := if n then -x else x

@[simp] lemma twist_twice (n : Bool) (x : R) : twist n (twist n x) = x := by
  cases n <;> simp [twist]
lemma twist_mul (n : Bool) (x y : R) : twist n x * y = twist n (x*y) := by
  cases n <;> simp [twist]
lemma mul_twist (n : Bool) (x y : R) : x * twist n y = twist n (x*y) := by
  cases n <;> simp [twist]

variable [StarRing R]

structure Obs (a : R) : Prop where
  sq : a * a = 1
  sa : star a = a

lemma Obs.mul (ha : Obs a) (hb : Obs b) (h : Commute a b) : Obs (a*b) :=
  ⟨by rw [mul_assoc,← mul_assoc b,h.symm.eq,mul_assoc a b b,hb.sq,mul_one,ha.sq],
   by rw [star_mul,ha.sa,hb.sa,h.symm.eq]⟩

lemma Obs.tw (ha : Obs a) (n : Bool) : Obs (twist n a) := by
  cases n <;> constructor <;> simp [twist,ha.sq,ha.sa]

lemma Obs.cancel (hb : Obs b) (hc : Obs c) (e : b * a * c = b * d * c) : a = d := by
  have h := congrArg (fun x => b*x*c) e
  simpa only [← mul_assoc,hb.sq,one_mul,mul_assoc a c c,mul_assoc d c c,hc.sq,mul_one] using h

structure Line (n : Bool) (a b c : R) : Prop where
  first : Obs a
  second : Obs b
  third : Obs c
  ab : Commute a b
  ac : Commute a c
  bc : Commute b c
  product : a*b*c = twist n 1

variable {n : Bool}
lemma Line.eq (h : Line n a b c) : a*b = twist n c := by
  have e := congrArg (· * c) h.product
  simpa only [mul_assoc,h.third.sq,mul_one,twist_mul,one_mul] using e

lemma Line.make (ha : Obs a) (hb : Obs b) (h : Commute a b) (e : a*b = twist n c) :
    Line n a b c := by
  have ec : c = twist n (a*b) := by rw [e,twist_twice]
  subst c
  have g := ha.mul hb h
  refine ⟨ha,hb,g.tw n,h,?_,?_,?_⟩
  · unfold Commute SemiconjBy
    rw [mul_twist,twist_mul,((Commute.refl a).mul_right h).eq]
  · unfold Commute SemiconjBy
    rw [mul_twist,twist_mul,(h.symm.mul_right (Commute.refl b)).eq]
  · rw [mul_twist,g.sq]

/-- The corners are fixed; every other sign is shared across two lines. -/
def Square (a d : R) : Prop :=
  ∃ b c u v x y z : R, Line false a b u ∧ Line false c d v ∧ Line false x y z ∧
    Line false a c x ∧ Line false b d y ∧ Line true u v z

theorem Square.anti (h : Square a d) : a*d = -(d*a) := by
  obtain ⟨b,c,u,v,x,y,z,h₁,h₂,h₃,k₁,k₂,k₃⟩ := h
  have e : b*d*(a*c) = -(a*b*(c*d)) := by
    rw [show b*d = y from k₂.eq, show a*c = x from k₁.eq,h₃.ab.symm.eq,
        show x*y = z from h₃.eq, show a*b = u from h₁.eq,show c*d = v from h₂.eq,
        show u*v = -z from k₃.eq,neg_neg]
  apply h₁.second.cancel h₂.first
  rw [mul_neg,neg_mul,← mul_assoc,h₁.ab.symm.eq,mul_assoc (a*b),h₂.ab.symm.eq,
    ← mul_assoc b d a, mul_assoc (b*d), e, neg_neg]

omit [StarRing R] in
lemma exchange (h : c*b = -(b*c)) : a*c*(b*d) = -(a*b*(c*d)) := by
  rw [mul_assoc,← mul_assoc c,h,neg_mul,mul_neg,mul_assoc b,mul_assoc]

theorem Square.make (ha : Obs a) (hb : Obs b) (hc : Obs c) (hd : Obs d)
    (ab : Commute a b) (ac : Commute a c) (bd : Commute b d) (cd : Commute c d)
    (ad : a*d = -(d*a)) (cb : c*b = -(b*c)) : Square a d := by
  have flip : d*a = -(a*d) := by rw [ad,neg_neg]
  have h : Commute (a*c) (b*d) := by
    unfold Commute SemiconjBy
    rw [exchange cb,exchange flip,ab.eq,cd.eq]
  have g : Commute (a*b) (c*d) := by
    unfold Commute SemiconjBy
    have bc : b*c = -(c*b) := by rw [cb,neg_neg]
    rw [exchange bc,exchange flip,ac.eq,bd.eq]
  refine ⟨b,c,a*b,c*d,a*c,b*d,a*c*(b*d),Line.make ha hb ab rfl,Line.make hc hd cd rfl,
    Line.make (ha.mul hc ac) (hb.mul hd bd) h rfl,Line.make ha hc ac rfl,
    Line.make hb hd bd rfl,Line.make (ha.mul hb ab) (hc.mul hd cd) g ?_⟩
  change _ = -_
  rw [exchange cb,neg_neg]

end Gadget
