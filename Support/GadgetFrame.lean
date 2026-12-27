import Support.GadgetSquare
import Mathlib.Tactic.Abel

/-! A tracial quotient can be used directly as the ambient star ring.
The corner unit is p 0, so none of the extraction uses polar decomposition. -/
namespace Gadget

abbrev Site := ZMod 2 × ZMod 2
@[simp] lemma twice (i : Site) : i+i = 0 := by
  exact (by decide : ∀ j : Site, j+j=0) i
@[simp] lemma back (i j : Site) : i+j+j = i := by rw [add_assoc,twice,add_zero]

structure Frame (R : Type*) [Ring R] [StarRing R] where
  p : Site → R
  X : Site → R
  idemp : ∀ i, p i * p i = p i
  sa : ∀ i, star (p i) = p i
  orth : ∀ i j, i ≠ j → p i * p j = 0
  sign : ∀ i, Obs (X i)
  zero : X 0 = 1
  act : ∀ i j, X i * X j = X (i+j)
  shift : ∀ i j, X i * p j = p (i+j) * X i

namespace Frame
variable {R : Type*} [Ring R] [StarRing R] (f : Frame R)
variable {i j k : Site} {F G H : R} {n : Bool}

structure Matches (i j : Site) (F : R) : Prop where
  sign : Obs F
  shift : ∀ t, F * f.p t = f.p (i+j+t) * F

def read (i j : Site) (F : R) := f.p 0 * f.X i * F * f.X j * f.p 0

theorem translation (i j : Site) : f.Matches i j (f.X (i+j)) :=
  ⟨f.sign _,f.shift _⟩

theorem read_id (i j : Site) : f.read i j (f.X (i+j)) = f.p 0 := by
  rw [read, mul_assoc (f.p _), f.act, ← add_assoc, twice, zero_add, mul_assoc (f.p _),
    (f.sign _).sq,mul_one,f.idemp]

theorem reverse (h : f.Matches i j F) : star (f.read i j F) = f.read j i F := by
  simp only [read,star_mul,f.sa,(f.sign _).sa,h.sign.sa,mul_assoc]

theorem commute_edge (h : f.Matches i j F) : Commute (f.p i + f.p j) F := by
  unfold Commute SemiconjBy
  rw [add_mul,mul_add,h.shift,h.shift,back,add_comm i j,back,add_comm]

theorem compare (hij : i ≠ j)
    (e : (f.p i + f.p j)*F = (f.p i + f.p j)*G) :
    f.read i j F = f.read i j G := by
  have hp := congrArg (f.p i * ·) e
  simp only [← mul_assoc,mul_add,f.orth i j hij,f.idemp,add_zero] at hp
  have q : f.p 0 * f.X i = f.X i * f.p i := by rw [f.shift,twice]
  rw [read,read,q,mul_assoc (f.X i) (f.p i) F,mul_assoc (f.X i) (f.p i) G,hp]

theorem moved (h : f.Matches i j F) :
    f.X i * F * f.X j * f.p 0 = f.p 0 * f.X i * F * f.X j := by
  rw [mul_assoc,f.shift,add_zero,← mul_assoc,mul_assoc (f.X _),h.shift,back,
      ← mul_assoc,f.shift,twice]

theorem right (h : f.Matches i j F) : f.read i j F = f.X i * F * f.X j * f.p 0 := by
  rw [read,← f.moved h,mul_assoc,f.idemp]

theorem left (h : f.Matches i j F) : f.read i j F = f.p 0 * f.X i * F * f.X j :=
  (f.right h).trans (f.moved h)

theorem multiply (h : f.Matches i j F) (g : f.Matches j k G) :
    f.read i j F * f.read j k G = f.read i k (F*G) := by
  rw [f.left h,f.right g,read]
  simp only [← mul_assoc]
  rw [mul_assoc _ (f.X j) (f.X j), (f.sign j).sq,mul_one]

theorem rev (h : f.Matches i j F) : f.Matches j i F :=
  ⟨h.sign,by intro t; rw [h.shift,add_comm i j]⟩

theorem recover (h : f.Matches i j F) :
    f.X i * f.read i j F * f.X j = f.p i * F := by
  rw [f.left h,← mul_assoc,← mul_assoc,← mul_assoc,f.shift,add_zero,
    mul_assoc (f.p _) (f.X i) (f.X i),(f.sign i).sq,mul_one,
    mul_assoc _ (f.X j) (f.X j),(f.sign j).sq,mul_one]

theorem compare_of_read (h : f.Matches i j F) (g : f.Matches i j G)
    (e : f.read i j F = f.read i j G) :
    (f.p i + f.p j)*F = (f.p i + f.p j)*G := by
  rw [add_mul,add_mul,← f.recover h,← f.recover g,← f.recover (f.rev h),
    ← f.recover (f.rev g),← f.reverse h,← f.reverse g,e]

theorem unitary (h : f.Matches i j F) :
    f.read i j F * star (f.read i j F) = f.p 0 ∧
    star (f.read i j F) * f.read i j F = f.p 0 := by
  have g : f.Matches j i F := ⟨h.sign,by intro t; rw [h.shift,add_comm i j]⟩
  rw [f.reverse h,f.multiply h g,f.multiply g h,h.sign.sq]
  constructor
  · simpa only [twice,f.zero] using f.read_id i i
  · simpa only [twice,f.zero] using f.read_id j j

theorem triangle (h : f.Matches i j F) (g : f.Matches j k G) (l : Line n F G H) :
    f.read i j F * f.read j k G = twist n (f.read i k H) := by
  rw [f.multiply h g,l.eq,read,read,mul_twist,twist_mul,twist_mul]

/-- Slot comparisons restrict each equality to one edge, not the whole matching. -/
def Gate (n : Bool) (i j k : Site) (U V W : R) :=
  ∃ A B C : R, f.Matches i j A ∧ f.Matches j k B ∧ f.Matches i k C ∧ Line n A B C ∧
    (f.p i+f.p j)*A = (f.p i+f.p j)*U ∧ (f.p j+f.p k)*B = (f.p j+f.p k)*V ∧
    (f.p i+f.p k)*C = (f.p i+f.p k)*W

theorem extract (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (h : f.Gate n i j k F G H) :
    f.read i j F * f.read j k G = twist n (f.read i k H) := by
  obtain ⟨A,B,C,ha,hb,_,l,e₁,e₂,e₃⟩ := h
  rw [← f.compare ij e₁,← f.compare jk e₂,← f.compare ik e₃,f.triangle ha hb l]

end Frame
end Gadget
