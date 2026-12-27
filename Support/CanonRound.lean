import Support.GadgetTranslations
import Support.SlicePolar

/-! A total matrix rule, fixed independently of which equation is
sampled. Singular inputs and inputs failing every test are covered by
the same polar completion. The sign Z is negative on site zero. -/
noncomputable section
namespace Canon
open Gadget MIPStar.Connes.AltPort

/-- The oriented slot (0,east), copied to the four blocks. -/
def raw {R : Type*} [Ring R] (P : R) (X : Site → R) (F : R) : R :=
  ∑ j, X j * (P * X 0 * F * X east * P) * X j

theorem map_raw {R S : Type*} [Ring R] [Ring S] (g : R →+* S)
    (P : R) (X : Site → R) (F : R) :
    g (raw P X F) = raw (g P) (fun j => g (X j)) (g F) := by
  simp only [raw,map_sum,map_mul]

variable {d : ℕ}

def projection (Z : UnitaryMatrix d) : CMatrix d := (2:ℂ)⁻¹ • (1 - Z.val)

def candidate (Z : UnitaryMatrix d) (X : Site → UnitaryMatrix d) (F : UnitaryMatrix d) :
    CMatrix d :=
  raw (projection Z) (fun j => (X j).val) F.val

/-- Choose the polar factor pointwise, with no context, label or
equation dependence except through the supplied matrix inputs. -/
def round (Z : UnitaryMatrix d) (X : Site → UnitaryMatrix d) (F : UnitaryMatrix d) :
    UnitaryMatrix d :=
  (Slice.polar d (candidate Z X F)).choose

theorem round_bound (Z : UnitaryMatrix d) (X : Site → UnitaryMatrix d)
    (F : UnitaryMatrix d) :
    rectHSNorm d ((round Z X F).val - candidate Z X F) ≤
      rectHSNorm d (star (candidate Z X F) * candidate Z X F - 1) :=
  (Slice.polar d (candidate Z X F)).choose_spec

end Canon
