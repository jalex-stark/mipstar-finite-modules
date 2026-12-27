import Support.GadgetSpectral

/-! Actual tests use matching squares and commuting contexts. Decode
these into abstract edges on the sound side, and realize every required
test on the same auxiliary qubit on the complete side. -/
namespace Gadget
open Finset
variable {R : Type*} [Ring R] [StarRing R]
namespace Coordinates
variable (c : Coordinates R)

def Triangle (n : Bool) (i j k : Site) (F G H : R) :=
  ∃ A B C : R, c.MatchTest (i+j) A ∧ c.MatchTest (j+k) B ∧ c.MatchTest (i+k) C ∧
    Line n A B C ∧ (c.p i+c.p j)*A = (c.p i+c.p j)*F ∧
    (c.p j+c.p k)*B = (c.p j+c.p k)*G ∧ (c.p i+c.p k)*C = (c.p i+c.p k)*H

structure Label (X : Site → R) (U : Site → Site → R) : Prop where
  atEdge : ∀ i j, i ≠ j → c.MatchTest (i+j) (U i j)
  right : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → c.Triangle false i j k (U i j) (X (j+k)) (U i k)
  left : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → c.Triangle false i j k (X (i+j)) (U j k) (U i k)

variable {X : Site → R} (torsion : ∀ x : R, x = -x → x = 0) (h : c.Common X)

theorem gate {n : Bool} {i j k : Site} {F G H : R} (g : c.Triangle n i j k F G H) :
    (c.frame torsion h).Gate n i j k F G H := by
  obtain ⟨A,B,C,ha,hb,hc,l,e⟩ := g
  exact ⟨A,B,C,c.matching torsion h ha,c.matching torsion h hb,c.matching torsion h hc,l,e⟩

theorem slots {U : Site → Site → R} (u : c.Label X U) :
    (c.frame torsion h).Slots U :=
  ⟨fun i j hij => c.matching torsion h (u.atEdge i j hij),
    fun i j k a b d => c.gate torsion h (u.right i j k a b d),
    fun i j k a b d => c.gate torsion h (u.left i j k a b d)⟩
end Coordinates

namespace Qubit
variable (f : Frame R) (mass : ∑ i, f.p i = 1)

omit [StarRing R] in
lemma equality {p q F G : R} (h : (p+q)*F = (p+q)*G) :
    (lift p + lift q) * lift F = (lift p + lift q)*lift G := by
  rw [← lift_add,← lift_mul,h,lift_mul]

theorem triangle {n : Bool} {i j k : Site} {F G H : R} (g : f.Gate n i j k F G H) :
    (amplify (f.coordinates mass)).Triangle n i j k (lift F) (lift G) (lift H) := by
  obtain ⟨A,B,C,ha,hb,hc,l,e₁,e₂,e₃⟩ := g
  exact ⟨lift A,lift B,lift C,tests (f.relation mass ha),tests (f.relation mass hb),
    tests (f.relation mass hc),line l,equality e₁,equality e₂,equality e₃⟩

theorem label {U : Site → Site → R} (u : f.Slots U) :
    (amplify (f.coordinates mass)).Label (fun s => lift (f.X s)) (fun i j => lift (U i j)) :=
  ⟨fun i j h => tests (f.relation mass (u.matchAt i j h)),
    fun i j k a b d => triangle f mass (u.right i j k a b d),
    fun i j k a b d => triangle f mass (u.left i j k a b d)⟩

end Qubit
end Gadget
