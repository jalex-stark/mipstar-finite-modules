import FiniteModules.Rates
import Support.SliceBase
import Mathlib.RingTheory.Congruence.Defs

/-!
Sequences that preserve vanishing normalized 2-norm errors on both sides.
This avoids imposing a uniform bound on the dimensions. Unitary sequences
belong to this ring, as do all their fixed polynomial combinations.
-/
noncomputable section
namespace Vanish
open Matrix Filter MIPStar.Connes.AltPort
open scoped Topology Matrix.Norms.Frobenius
variable {ι : Type} (f : Vanish.Gauge ι) (d : ι → ℕ)

abbrev Seq := ∀ i, CMatrix (d i)

def Small (x : Seq d) := Vanish.Decays (fun i => rectHSNorm (d i) (x i)) f

theorem zero : Small f d 0 := by
  simp only [Small,Pi.zero_apply,rectHSNorm_zero]
  exact Sec7.Smooth.Rapid.zero

variable {f d} {x y : Seq d}

theorem Small.add (hx : Small f d x) (hy : Small f d y) : Small f d (x+y) := by
  unfold Small at *
  exact Sec7.Smooth.rapid_squeeze (fun _ => rectHSNorm_nonneg _ _)
    (fun _ => rectHSNorm_add_le _ _ _) (hx.add hy)

theorem Small.neg (hx : Small f d x) : Small f d (-x) := by
  simpa only [Small,Pi.neg_apply,rectHSNorm,norm_neg] using hx

theorem Small.adj (hx : Small f d x) : Small f d (star x) := by
  simpa only [Small,Pi.star_apply,Matrix.star_eq_conjTranspose,rectHSNorm_conjTranspose] using hx

theorem scale (c : ℂ) (hx : Small f d x) : Small f d (c • x) := by
  simpa only [Small,Pi.smul_apply,rectHSNorm_smul] using
    (show Vanish.Decays _ f from hx).const_mul ‖c‖

variable (f d)

def controlled : Subring (Seq d) where
  carrier := {x | ∀ y, Small f d y → Small f d (x*y) ∧ Small f d (y*x)}
  zero_mem' := by intro y _; simp only [zero_mul,mul_zero]; exact ⟨zero f d,zero f d⟩
  one_mem' := by intro y h; simp [h]
  add_mem' := by
    intro a b ha hb y h
    rw [add_mul,mul_add]
    exact ⟨(ha y h).1.add (hb y h).1,(ha y h).2.add (hb y h).2⟩
  mul_mem' := by
    intro a b ha hb y h
    rw [mul_assoc,← mul_assoc y]
    exact ⟨(ha _ (hb y h).1).1,(hb _ (ha y h).2).2⟩
  neg_mem' := by
    intro a ha y h
    rw [neg_mul,mul_neg]
    exact ⟨(ha y h).1.neg,(ha y h).2.neg⟩

def lift (U : ∀ i, UnitaryMatrix (d i)) : controlled f d :=
  ⟨fun i => (U i).val, by
    intro y h
    constructor
    · simpa only [Small,Pi.mul_apply,rectHSNorm_unitary_mul] using h
    · simpa only [Small,Pi.mul_apply,rectHSNorm_mul_unitary] using h⟩

def adj (a : controlled f d) : controlled f d :=
  ⟨star a.val, by
    intro y h
    obtain ⟨h₁,h₂⟩ := a.property _ h.adj
    exact ⟨by simpa only [StarMul.star_mul,star_star] using h₂.adj,
      by simpa only [StarMul.star_mul,star_star] using h₁.adj⟩⟩

def rel : RingCon (controlled f d) where
  r x y := Small f d (x.val-y.val)
  iseqv := by
    constructor
    · intro a; rw [sub_self]; exact zero f d
    · intro a b h; simpa only [neg_sub] using h.neg
    · intro a b c h k; simpa only [sub_add_sub_cancel] using h.add k
  add' := by
    intro a b c e h k
    change Small f d ((a.val+c.val)-(b.val+e.val))
    rw [show (a.val+c.val)-(b.val+e.val) = (a.val-b.val)+(c.val-e.val) by abel]
    exact h.add k
  mul' := by
    intro a b c e h k
    change Small f d (a.val*c.val-b.val*e.val)
    have g := (a.property _ k).1.add (e.property _ h).2
    rwa [mul_sub,sub_mul,sub_add_sub_cancel] at g

end Vanish
