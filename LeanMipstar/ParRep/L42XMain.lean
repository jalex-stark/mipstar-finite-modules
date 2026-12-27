import LeanMipstar.ParRep.L42XBounds

/-!
# BVY `claim:xi-change-x`, equations `eq:xi-change-1` and `eq:xi-change-2`

The bound holds with constant one. We use the full conditional product laws, applying
quantum Raz separately on each supported cell. The two individual inequalities also
hold for different local dimensions and without a symmetry assumption on the vector.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.BVY4.L42.XiX

open SkewReal BVYStates GammaReal QInfo Skew.SkewSetup L43

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  {St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB}
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

local notation "S₀" => realSetup C hG hα0 hα1 St.corr_isProb
local notation "H₀" => hol S₀

/-- BVY `eq:xi-change-1` with constant one, for an arbitrary strategy. -/
theorem xi_average (hm : C.card < n) (hW : 0 < (H₀).pW) :
    ((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) * ∑ i, ∑ o, ∑ r,
        (lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : EReal) *
          mutualInfo (xiYE G α x₀ y₀ C St r o) ≤
      (deltaC C G α x₀ y₀ St.corr : EReal) := by
  refine average_le hG hα0 hα1 hm hW
    (fun s k => (mutualInfo (razMarg k (xiCell G α x₀ y₀ C St s))).toReal)
    (fun _ o r => mutualInfo (xiYE G α x₀ y₀ C St r o)) ?_ ?_
  · intro s hs
    obtain ⟨hd, h⟩ := xi_bound hG hα0 hα1 hm hW s hs
    exact ⟨fun k => (mi_coe_toReal (isDensity_razMarg k hd)).2, h⟩
  · intro i o r hs
    obtain ⟨hx, hy⟩ := normalizers hG hα0 hα1 hW o r hs
    have hd := (xi_bound hG hα0 hα1 hm hW _ hs).1
    rw [(mi_coe_toReal (isDensity_razMarg i.1 hd)).1, xiCell, xi_marg St hα0 hα1 o r hx hy]

/-- BVY `eq:xi-change-2` with constant one, for an arbitrary strategy. -/
theorem lam_average (hm : C.card < n) (hW : 0 < (H₀).pW) :
    ((1 / ((n - C.card : ℕ) : ℝ) : ℝ) : EReal) * ∑ i, ∑ o, ∑ r,
        (lawOR G α x₀ y₀ C hG hα0 hα1 St i o r : EReal) *
          mutualInfo (lamXE G α x₀ y₀ C St r o) ≤
      (deltaC C G α x₀ y₀ St.corr : EReal) := by
  refine average_le hG hα0 hα1 hm hW
    (fun s k => (mutualInfo (razMarg k (lamCell G α x₀ y₀ C St s))).toReal)
    (fun _ o r => mutualInfo (lamXE G α x₀ y₀ C St r o)) ?_ ?_
  · intro s hs
    obtain ⟨hd, h⟩ := lam_bound hG hα0 hα1 hm hW s hs
    exact ⟨fun k => (mi_coe_toReal (isDensity_razMarg k hd)).2, h⟩
  · intro i o r hs
    obtain ⟨hx, hy⟩ := normalizers hG hα0 hα1 hW o r hs
    have hd := (lam_bound hG hα0 hα1 hm hW _ hs).1
    rw [(mi_coe_toReal (isDensity_razMarg i.1 hd)).1, lamCell, lam_marg St hα0 hα1 o r hx hy]

end MIPStar.BVY4.L42.XiX

namespace MIPStar.BVY4.L42

open SkewReal XiX

/-- BVY `claim:xi-change-x` (lines 1115–1165). Both mutual information estimates hold
with the same universal constant `K = 1`. -/
theorem xiChangeX : XiChangeX := by
  refine ⟨1, one_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ ι _ _ G α x₀ y₀ n C hG hα0 hα1 St hm hW _
  have hw : 0 < (realSetup C hG hα0 hα1 St.corr_isProb).hol.pW := by
    change 0 < (realSetup C hG hα0 hα1 St.corr_isProb).pW
    rwa [pW_eq_probWC]
  rw [one_mul]
  exact ⟨xi_average hG hα0 hα1 hm hw, lam_average hG hα0 hα1 hm hw⟩

end MIPStar.BVY4.L42
