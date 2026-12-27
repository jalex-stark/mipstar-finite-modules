import Support.GadgetTriangle

/-! A label consists of twelve independent slots. Triangle gates with
identity on one edge force all twelve readings to agree, without assuming
that the matchings agree on any untested edge. -/
namespace Gadget
namespace Frame
variable {R : Type*} [Ring R] [StarRing R] (f : Frame R)
variable {i j k a b : Site} {F : R}

lemma support (i j : Site) (F : R) :
    f.p 0 * f.read i j F = f.read i j F ∧ f.read i j F * f.p 0 = f.read i j F := by
  constructor
  · simp only [read,← mul_assoc,f.idemp]
  · rw [read,mul_assoc,f.idemp]

structure Slots (U : Site → Site → R) : Prop where
  matchAt : ∀ i j, i ≠ j → f.Matches i j (U i j)
  right : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → f.Gate false i j k (U i j) (f.X (j+k)) (U i k)
  left : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → f.Gate false i j k (f.X (i+j)) (U j k) (U i k)

variable {U V W : Site → Site → R}
theorem along (h : f.Slots U) (ij : i ≠ j) (ik : i ≠ k) :
    f.read i j (U i j) = f.read i k (U i k) := by
  by_cases e : j=k
  · subst k; rfl
  have g := f.extract ij e ik (h.right i j k ij e ik)
  rw [f.read_id,(f.support _ _ _).2] at g
  exact g

theorem across (h : f.Slots U) (ik : i ≠ k) (jk : j ≠ k) :
    f.read i k (U i k) = f.read j k (U j k) := by
  by_cases e : i=j
  · subst j; rfl
  have g := f.extract e jk ik (h.left i j k e jk ik)
  rw [f.read_id,(f.support _ _ _).1] at g
  exact g.symm

theorem transport (h : f.Slots U) (ij : i ≠ j) (ab : a ≠ b) :
    f.read i j (U i j) = f.read a b (U a b) := by
  obtain ⟨t,it,at'⟩ := (by decide : ∀ i a : Site, ∃ t, i ≠ t ∧ a ≠ t) i a
  exact (f.along h ij it).trans ((f.across h it at').trans (f.along h at' ab))

def value (U : Site → Site → R) := f.read 0 (1,0) (U 0 (1,0))

theorem realizes (h : f.Slots U) (ij : i ≠ j) : f.read i j (U i j) = f.value U :=
  f.transport h ij (by decide : (0:Site) ≠ (1,0))

theorem backwards (h : f.Slots U) (ij : i ≠ j) :
    f.read j i (U i j) = star (f.value U) := by
  rw [← f.realizes h ij,f.reverse (h.matchAt i j ij)]

theorem value_unitary (h : f.Slots U) :
    f.value U * star (f.value U) = f.p 0 ∧ star (f.value U) * f.value U = f.p 0 :=
  f.unitary (h.matchAt 0 (1,0) (by decide))

theorem product {n : Bool} (h : f.Slots U) (g : f.Slots V) (r : f.Slots W)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (eq : f.Gate n i j k (U i j) (V j k) (W i k)) :
    f.value U * f.value V = twist n (f.value W) := by
  rw [← f.realizes h ij,← f.realizes g jk,← f.realizes r ik,f.extract ij jk ik eq]

end Frame

namespace Model
variable {R : Type*} [Ring R] [StarRing R] {u : R}
theorem slots (h : IsU u) : (frame R).Slots (slot u) := by
  refine ⟨fun i j _ => slot_match h i j,?_,?_⟩
  · intro i j k ij jk ik
    exact realize ij jk ik (slot_match h _ _) ((frame R).translation j k) (slot_match h _ _)
      h IsU.one (slot_read h ij) ((frame R).read_id j k) (slot_read h ik) (mul_one _)
  · intro i j k ij jk ik
    exact realize ij jk ik ((frame R).translation i j) (slot_match h _ _) (slot_match h _ _)
      IsU.one h ((frame R).read_id i j) (slot_read h jk) (slot_read h ik) (one_mul _)

theorem value_slot (h : IsU u) : (frame R).value (slot u) = embed u :=
  slot_read h (by decide : (0:Site) ≠ (1,0))

end Model
end Gadget
