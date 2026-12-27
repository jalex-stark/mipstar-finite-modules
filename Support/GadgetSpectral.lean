import Support.GadgetTranslations
import Support.GadgetSlots

/-! Conversely, any four orthogonal projections summing to one admit
the two coordinate signs. Matching blocks pass both signed tests after
the same two-dimensional amplification. -/
namespace Gadget
open Finset
variable {R : Type*} [Ring R] [StarRing R]
namespace Frame
variable (f : Frame R) (mass : ∑ i, f.p i = 1)

def Z (b : Bool) := ∑ i, pol (bit b i) (f.p i)

theorem eigen (b : Bool) (i : Site) :
    f.Z b * f.p i = pol (bit b i) (f.p i) := by
  rw [Z,sum_mul,sum_eq_single i,pol_mul,f.idemp]
  · intro j _ h
    rw [pol_mul,f.orth _ _ h]
    simp [pol]
  · simp

include mass in
lemma determined {a d : R} (h : ∀ i, a * f.p i = d * f.p i) : a = d := by
  have e := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rwa [← mul_sum,← mul_sum,mass,mul_one,mul_one] at e

include mass in
theorem Z_obs (b : Bool) : Obs (f.Z b) := by
  constructor
  · apply f.determined mass; intro i
    rw [mul_assoc,f.eigen,mul_pol,f.eigen,one_mul]
    unfold pol; split <;> simp
  · simp only [Z,star_sum,pol,apply_ite star,f.sa,star_neg]

def coordinates (mass : ∑ i, f.p i = 1) : Coordinates R where
  p := f.p
  Z := f.Z
  sa := f.sa
  idemp := f.idemp
  orth := f.orth
  total := mass
  obs := f.Z_obs mass
  eigen := f.eigen

theorem relation {F : R} {i j : Site} (h : f.Matches i j F) :
    (f.coordinates mass).Relation (i+j) F := by
  refine ⟨h.sign,?_⟩
  intro b
  change f.Z b * F = pol _ (F * f.Z b)
  apply f.determined mass; intro t
  rw [mul_assoc,h.shift,← mul_assoc,f.eigen,pol_mul,pol_mul,mul_assoc,f.eigen,
    mul_pol,h.shift,bit_add,pol_add]

end Frame

namespace Qubit
omit [StarRing R] in
@[simp] lemma lift_zero : lift (0 : R) = 0 := by
  have h := lift_add (0:R) 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

omit [StarRing R] in
lemma lift_pol (k : Bit) (x : R) : lift (pol k x) = pol k (lift x) := by
  unfold pol; split <;> simp

omit [StarRing R] in
lemma lift_sum {ι : Type*} [Fintype ι] (g : ι → R) :
    ∑ i, lift (g i) = lift (∑ i, g i) := by
  let f : R →+ Amp R := ⟨⟨lift,lift_zero⟩,lift_add⟩
  exact (map_sum f g univ).symm

lemma line {n : Bool} {a b d : R} (h : Line n a b d) :
    Line n (lift a) (lift b) (lift d) := by
  apply Line.make (obs h.first) (obs h.second)
  · unfold Commute SemiconjBy
    rw [← lift_mul,h.ab.eq,lift_mul]
  · rw [← lift_mul,h.eq]
    cases n <;> simp [twist]

def amplify (c : Coordinates R) : Coordinates (Amp R) where
  p i := lift (c.p i)
  Z b := lift (c.Z b)
  sa i := by rw [← lift_star,c.sa]
  idemp i := by rw [← lift_mul,c.idemp]
  orth i j h := by rw [← lift_mul,c.orth _ _ h,lift_zero]
  total := by rw [lift_sum,c.total,lift_one]
  obs b := obs (c.obs b)
  eigen b i := by rw [← lift_mul,c.eigen,lift_pol]

theorem tests {c : Coordinates R} {F : R} {s : Site} (h : c.Relation s F) :
    (amplify c).MatchTest s (lift F) :=
  ⟨obs h.1,fun b => test_lift (c.obs b) h.1 (h.2 b)⟩

theorem common (f : Frame R) (mass : ∑ i, f.p i = 1) :
    (amplify (f.coordinates mass)).Common (fun s => lift (f.X s)) := by
  refine ⟨by rw [f.zero,lift_one],line ?_,?_⟩
  · apply Line.make (f.sign _) (f.sign _)
    · unfold Commute SemiconjBy
      rw [f.act,f.act,add_comm]
    · rw [f.act,show east+north = both by decide]; rfl
  · intro s _
    have h := f.relation mass (f.translation s 0)
    rw [add_zero] at h
    exact tests h

end Qubit

namespace Model
theorem total : ∑ i, (frame R).p i = 1 := by
  change ∑ i, (P i : Four R) = 1
  ext i j
  rw [Matrix.sum_apply,sum_eq_single i]
  · simp [P,spike,block,Matrix.one_apply]
  · intro k _ h; simp [P,spike,block,Ne.symm h]
  · simp

end Model
end Gadget
