import Support.GadgetFrame

/-! Four-by-four block matrix realization of the corner and translations.
The base ring can itself be any matrix algebra. -/
namespace Gadget

structure IsU {R : Type*} [Ring R] [StarRing R] (u : R) : Prop where
  right : u * star u = 1
  left : star u * u = 1

namespace IsU
variable {R : Type*} [Ring R] [StarRing R] {u v : R}
lemma one : IsU (1 : R) := ⟨by simp,by simp⟩
lemma mul (hu : IsU u) (hv : IsU v) : IsU (u*v) :=
  ⟨by rw [star_mul,mul_assoc,← mul_assoc v,hv.right,one_mul,hu.right],
   by rw [star_mul,mul_assoc,← mul_assoc (star u),hu.left,one_mul,hv.left]⟩
lemma adj (hu : IsU u) : IsU (star u) := ⟨by rw [star_star,hu.left],by rw [star_star,hu.right]⟩
end IsU

namespace Model
abbrev Four (R : Type*) := Matrix Site Site R
variable {R : Type*} [Ring R]

def block (s : Site) (u : Site → R) : Four R :=
  Matrix.of fun i j => if i+s=j then u i else 0

theorem prod (s t : Site) (u v : Site → R) :
    block s u * block t v = block (s+t) (fun i => u i * v (i+s)) := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (i+s)]
  · simp [block,add_assoc,mul_ite]
  · intro b _ h; simp [block,Ne.symm h]
  · simp

theorem identity : block 0 (fun _ => (1 : R)) = 1 := by
  ext i j
  simp [block,Matrix.one_apply]

theorem twist_block (s : Site) (u : Site → R) (n : Bool) :
    twist n (block s u) = block s (fun i => twist n (u i)) := by
  cases n
  · rfl
  · ext i j; by_cases h : i+s=j <;> simp [block,twist,h]

theorem block_zero (s : Site) : block s (fun _ => (0 : R)) = 0 := by
  ext i j; simp [block]

def spike (k : Site) (a : R) (i : Site) := if i=k then a else 0
def P (k : Site) : Four R := block 0 (spike k 1)
def T (s : Site) : Four R := block s (fun _ => 1)
def embed (a : R) : Four R := block 0 (spike 0 a)

theorem spike_mul (k : Site) (a b : R) :
    block 0 (spike k a) * block 0 (spike k b) = block 0 (spike k (a*b)) := by
  rw [prod,add_zero]
  congr 1
  funext i
  by_cases h : i=k <;> simp [spike,h]

theorem shift (s k : Site) (u : Site → R) :
    block s u * P k = P (s+k) * block s u := by
  rw [P,P,prod,prod,zero_add,add_zero]
  congr 1
  funext i
  have e : i+s = k ↔ i=s+k := by
    constructor
    · intro h; rw [← h,add_comm s,back]
    · intro h; rw [h,add_comm s,back]
  simp [spike,e,mul_ite,ite_mul]

theorem act (s t : Site) : (T s : Four R) * T t = T (s+t) := by
  simp [T,prod]

theorem orth (i j : Site) (h : i ≠ j) : (P i : Four R) * P j = 0 := by
  rw [P,P,prod,add_zero,← block_zero 0]
  congr 1
  funext k
  by_cases e : k=i
  · simp [spike,e,h]
  · simp [spike,e]

variable [StarRing R]

theorem adjoint (s : Site) (u : Site → R) :
    star (block s u) = block s (fun i => star (u (i+s))) := by
  ext i j
  by_cases h : i+s=j
  · subst j; simp [Matrix.star_apply,block]
  have e : j+s ≠ i := by intro e; apply h; rw [← e,back]
  simp [Matrix.star_apply,block,h,e]

def frame (R : Type*) [Ring R] [StarRing R] : Frame (Four R) where
  p := P
  X := T
  idemp i := by rw [P,spike_mul,one_mul]
  sa i := by simp [P,adjoint,spike,apply_ite star]; rfl
  orth := orth
  sign i := ⟨by rw [act,twice,T,identity], by simp [T,adjoint]⟩
  zero := identity
  act := act
  shift i j := shift i j _

/-- Any signed matching supported on the correct translated diagonal
reads out exactly its chosen block in the common corner. -/
theorem read (i j : Site) (u : Site → R)
    (h : (frame R).Matches i j (block (i+j) u)) :
    (frame R).read i j (block (i+j) u) = embed (u i) := by
  rw [(frame R).left h]
  change P 0 * T i * block (i+j) u * T j = _
  rw [P,T,T,prod,prod,prod,zero_add,← add_assoc i i,twice,zero_add,twice,embed]
  congr 1
  funext k
  by_cases e : k=0 <;> simp [spike,e]

end Model
end Gadget
