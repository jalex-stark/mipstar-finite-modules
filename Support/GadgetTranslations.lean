import Support.GadgetCoordinates

/-! The one commuting triple and the coordinate matching checks suffice
to build the translation frame used throughout edge extraction. -/
namespace Gadget
abbrev east : Site := (1,0)
abbrev north : Site := (0,1)
abbrev both : Site := (1,1)

variable {R : Type*} [Ring R] [StarRing R]
variable {X : Site → R}

lemma action (e : X 0 = 1) (l : Line false (X east) (X north) (X both)) (i j : Site) :
    X i * X j = X (i+j) := by
  have a : X east * X north = X both := l.eq
  have b : X east * X both = X north := by rw [← a,← mul_assoc,l.first.sq,one_mul]
  have c : X north * X both = X east := by rw [← a,l.ab.eq,← mul_assoc,l.second.sq,one_mul]
  have cases4 : ∀ i : Site, i=0 ∨ i=east ∨ i=north ∨ i=both := by decide
  rcases cases4 i with rfl | rfl | rfl | rfl <;>
    rcases cases4 j with rfl | rfl | rfl | rfl <;>
    simp only [zero_add,add_zero,twice,e,one_mul,mul_one,l.first.sq,l.second.sq,l.third.sq,
      l.ab.symm.eq,l.ac.symm.eq,l.bc.symm.eq,a,b,c,show east+north=both by decide,
      show north+east=both by decide,show east+both=north by decide,
      show both+east=north by decide,show north+both=east by decide,
      show both+north=east by decide]

namespace Coordinates
variable (c : Coordinates R)

structure Common (X : Site → R) : Prop where
  zero : X 0 = 1
  triple : Line false (X east) (X north) (X both)
  matchAt : ∀ s, s ≠ 0 → c.MatchTest s (X s)

variable (torsion : ∀ x : R, x = -x → x = 0) (h : c.Common X)

def frame (torsion : ∀ x : R, x = -x → x = 0) (h : c.Common X) : Frame R where
  p := c.p
  X := X
  idemp := c.idemp
  sa := c.sa
  orth := c.orth
  sign s := by
    by_cases he : s = 0
    · rw [he,h.zero]; exact ⟨one_mul _,star_one _⟩
    · exact (h.matchAt s he).1
  zero := h.zero
  act := action h.zero h.triple
  shift s i := by
    by_cases he : s = 0
    · rw [he,h.zero,zero_add,one_mul,mul_one]
    · exact c.shift torsion (h.matchAt s he) i

theorem matching {i j : Site} {F : R} (hf : c.MatchTest (i+j) F) :
    (c.frame torsion h).Matches i j F :=
  ⟨hf.1,c.shift torsion hf⟩

/-- In a normalized tracial state the distinguished corner has weight 1/4. -/
theorem trace {K : Type*} [Field K] [CharZero K] {τ : R →+ K} (tr : ∀ a b, τ (a*b) = τ (b*a)) (norm : τ 1 = 1)
    (f : Frame R) (mass : ∑ i, f.p i = 1) : τ (f.p 0) = 1/4 := by
  have same (i : Site) : τ (f.p i) = τ (f.p 0) := by
    calc
      τ (f.p i) = τ ((f.p i * f.X i) * f.X i) := by rw [mul_assoc,(f.sign i).sq,mul_one]
      _ = τ (f.X i * (f.p i * f.X i)) := tr _ _
      _ = _ := by rw [← mul_assoc,f.shift,twice,mul_assoc,(f.sign i).sq,mul_one]
  have g := congrArg τ mass
  rw [map_sum,norm] at g
  rw [Finset.sum_congr rfl (fun i _ => same i)] at g
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Site = 4 by decide,nsmul_eq_mul] at g
  exact eq_div_iff (by exact_mod_cast (by decide : (4:ℕ) ≠ 0) : (4:K) ≠ 0) |>.mpr (by simpa [mul_comm] using g)

end Coordinates
end Gadget
