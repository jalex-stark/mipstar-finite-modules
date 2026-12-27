import Support.VanishRing
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Support.GadgetSquare

/-!
Quotient by normalized Hilbert–Schmidt errors tending to zero. The
quotient is a star ring without additive 2-torsion. Its equalities
mean rapid decay of errors along the supplied filter and scale.
-/
noncomputable section
namespace Vanish
open Filter MIPStar.Connes.AltPort
variable {ι : Type} (f : Vanish.Gauge ι) (d : ι → ℕ)

abbrev Limit := (rel f d).Quotient

variable {f d}
def send (x : controlled f d) : Limit f d := (x : (rel f d).Quotient)

lemma eq (a b : controlled f d) : send a = send b ↔ Small f d (a.val-b.val) :=
  (rel f d).eq

lemma onto (z : Limit f d) : ∃ a, send a = z :=
  Quotient.mk''_surjective z

def invol (f : Vanish.Gauge ι) (d : ι → ℕ) : Limit f d → Limit f d :=
  Quotient.map (sa := (rel f d).toSetoid) (sb := (rel f d).toSetoid) (adj f d) (by
    intro a b h
    change Small f d (a.val-b.val) at h
    change Small f d (star a.val - star b.val)
    simpa only [star_sub] using h.adj)

instance instStarRing : StarRing (Limit f d) where
  star := invol f d
  star_involutive := by
    intro x
    obtain ⟨a,rfl⟩ := onto x
    change send (adj f d (adj f d a)) = send a
    exact congrArg send (Subtype.ext (star_star a.val))
  star_mul := by
    intro x y
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    change send (adj f d (a*b)) = send (adj f d b * adj f d a)
    exact congrArg send (Subtype.ext (star_mul a.val b.val))
  star_add := by
    intro x y
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    change send (adj f d (a+b)) = send (adj f d a + adj f d b)
    exact congrArg send (Subtype.ext (star_add a.val b.val))

lemma torsion (x : Limit f d) (h : x = -x) : x = 0 := by
  obtain ⟨a,rfl⟩ := onto x
  have s := (eq a (-a)).mp h
  change Small f d (a.val - -a.val) at s
  rw [sub_neg_eq_add,← two_smul ℂ a.val] at s
  have e := scale (2:ℂ)⁻¹ s
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at e
  apply (eq a 0).mpr
  exact (sub_zero a.val).symm ▸ e

def sign (f : Vanish.Gauge ι) (d : ι → ℕ) (U : ∀ i, UnitaryMatrix (d i)) := send (lift f d U)

theorem obs (f : Vanish.Gauge ι) (d : ι → ℕ) (U : ∀ i, UnitaryMatrix (d i))
    (h : ∀ i, (U i).val.IsHermitian) : Gadget.Obs (sign f d U) := by
  constructor
  · change send (lift f d U * lift f d U) = send 1
    apply congrArg send; apply Subtype.ext; funext i
    change (U i).val * (U i).val = 1
    exact (congrArg (· * (U i).val) (h i).eq.symm).trans (U i).prop.1
  · change send (adj f d (lift f d U)) = send (lift f d U)
    exact congrArg send (Subtype.ext (funext fun i => (h i).eq))

end Vanish
