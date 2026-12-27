import LeanMipstar.ParRep.L42XAverage
import LeanMipstar.ParRep.L44Op

/-!
# Both quantum Raz bounds in BVY `claim:xi-change-x`

For each supported realization of the message and the two coarse answers, we dominate
the varying side of the measurement by the identity. Its trace is at most one. This
gives the same logarithmic bound on both sets of mutual informations.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.BVY4.L42.XiX

open SkewReal BVYStates GammaReal QInfo Skew.SkewSetup L43

section Effects

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- BVY `eq:claim23-2`. A convex average of effects is an effect. -/
theorem avg_compl_psd {Z : Type} [Fintype Z] (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hp1 : ∑ z, p z = 1) (F : Z → Matrix ι ι ℂ) (hF : ∀ z, (1 - F z).PosSemidef) :
    (1 - avgOp p F).PosSemidef := by
  have h := avgOp_posSemidef p hp (fun z => 1 - F z) hF
  simpa only [avgOp, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    ← Complex.ofReal_sum, hp1, Complex.ofReal_one, one_smul] using h

/-- BVY `eq:claim23-2`. Both reduced reference operators have trace in `[Z,1]`. -/
theorem reference_bounds {S : Matrix ι ι ℂ} {T : Matrix κ κ ℂ}
    (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hS1 : (1 - S).PosSemidef) (hT1 : (1 - T).PosSemidef)
    (ψ : ι × κ → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (expect ψ (S ⊗ₖ 1) ∈ Set.Icc (expect ψ (S ⊗ₖ T)) 1) ∧
    (expect ψ (1 ⊗ₖ T) ∈ Set.Icc (expect ψ (S ⊗ₖ T)) 1) := by
  have h₁ := XiY.expect_kron_nonneg hS hT1 ψ
  have h₂ := XiY.expect_kron_nonneg hS1 (PosSemidef.one (n := κ)) ψ
  have h₃ := XiY.expect_kron_nonneg hS1 hT ψ
  have h₄ := XiY.expect_kron_nonneg (PosSemidef.one (n := ι)) hT1 ψ
  simp only [L44.kron_sub_right, L44.kron_sub_left, one_kronecker_one, expect, sub_mulVec,
    one_mulVec, hψ, dotProduct_sub, Complex.sub_re, Complex.one_re, sub_nonneg] at h₁ h₂ h₃ h₄
  exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩

/-- BVY `eq:claim23-2b`. Dropping the reference trace increases the logarithmic bound. -/
theorem drop_reference {r z : ℝ} (hz : 0 < z) (hr : r ∈ Set.Icc z 1) :
    Real.logb 2 (r / z) ≤ Real.logb 2 (1 / z) :=
  Real.logb_le_logb_of_le one_lt_two (div_pos (hz.trans_le hr.1) hz)
    (div_le_div_of_nonneg_right hr.2 hz.le)

end Effects

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}
  {St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB}
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

local notation "S₀" => realSetup C hG hα0 hα1 St.corr_isProb
local notation "H₀" => hol S₀

/-- BVY `eq:claim23-2`. Apply the trace bounds to the two averaged measurements. -/
theorem cell_refs (hW : 0 < (H₀).pW) (s : Smp C X Y A B) (hs : (H₀).QTV s ≠ 0) :
    (expect St.ψ (SA G α x₀ C St s ⊗ₖ 1) ∈ Set.Icc (cellProb G α x₀ y₀ C St s) 1) ∧
    (expect St.ψ (1 ⊗ₖ TB G α y₀ C St s) ∈ Set.Icc (cellProb G α x₀ y₀ C St s) 1) := by
  have hp := questions_normalized hG hα0 hα1 hW s hs
  refine reference_bounds (SA_psd St hα0 hα1 s) (TB_psd St hα0 hα1 s) ?_ ?_ St.ψ St.norm_ψ
  · refine avg_compl_psd _ (PXs_nonneg hα0 hα1 s) ?_ _
      (fun x => one_sub_margOp_psd (rIn C) (St.alice x) s.2.1)
    unfold PXs
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ => (hp k).1
  · refine avg_compl_psd _ (PYs_nonneg hα0 hα1 s) ?_ _
      (fun y => one_sub_margOp_psd (rIn C) (St.bob y) s.2.2)
    unfold PYs
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ => (hp k).2

/-- The full classical-quantum state in BVY `eq:xi-change-1` at a cell. -/
noncomputable def xiCell (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) (C : Finset (Fin n))
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (s : Smp C X Y A B) :=
  genState (PYs G α y₀ C s) (Mxi G α x₀ C St s)

/-- The full classical-quantum state in BVY `eq:xi-change-2` at a cell. -/
noncomputable def lamCell (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) (C : Finset (Fin n))
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (s : Smp C X Y A B) :=
  genState (PXs G α x₀ C s) (Mlam G α y₀ C St s)

local notation "ξ" => xiCell G α x₀ y₀ C St
local notation "λ₀" => lamCell G α x₀ y₀ C St
local notation "Z₀" => cellProb G α x₀ y₀ C St

/-- BVY `eq:xi-change-1` before averaging. The `Y` register is classical and the
varying measurement acts on Bob's side, which is traced out. -/
theorem xi_bound (hm : C.card < n) (hW : 0 < (H₀).pW) (s : Smp C X Y A B)
    (hs : (H₀).QTV s ≠ 0) :
    IsDensity (ξ s) ∧ ∑ k, (mutualInfo (razMarg k (ξ s))).toReal ≤ Real.logb 2 (1 / Z₀ s) := by
  have hp := questions_normalized hG hα0 hα1 hW s hs
  have hz := cellProb_pos hG hα0 hα1 hm hW s hs
  have hz' : 0 < genZ (PYs G α y₀ C s) (Mxi G α x₀ C St s) := by
    rw [genZ_xi St hα0 hα1]; exact hz
  refine ⟨genState_isDensity _ (PYs_nonneg hα0 hα1 s) _
    (fun z => QInfo.PosSemidef.traceB (pureState_posSemidef _)) hz', ?_⟩
  have h : ∑ k, (mutualInfo (razMarg k (ξ s))).toReal ≤
      Real.logb 2 (expect St.ψ (SA G α x₀ C St s ⊗ₖ 1) /
        genZ (PYs G α y₀ C s) (Mxi G α x₀ C St s)) :=
    cellA (bW G α y₀ (oS C s)) (bW_nonneg _ hα0 hα1) (fun k => (hp k).2)
      (SA_psd St hα0 hα1 s) (bobS C St s) (bobS_psd St s)
      (fun y => one_sub_margOp_psd (rIn C) (St.bob y) s.2.2) St.ψ hz'
  rw [genZ_xi St hα0 hα1] at h
  exact h.trans (drop_reference hz (cell_refs hG hα0 hα1 hW s hs).1)

/-- BVY `eq:xi-change-2` before averaging, with the two players exchanged. -/
theorem lam_bound (hm : C.card < n) (hW : 0 < (H₀).pW) (s : Smp C X Y A B)
    (hs : (H₀).QTV s ≠ 0) :
    IsDensity (λ₀ s) ∧
      ∑ k, (mutualInfo (razMarg k (λ₀ s))).toReal ≤ Real.logb 2 (1 / Z₀ s) := by
  have hp := questions_normalized hG hα0 hα1 hW s hs
  have hz := cellProb_pos hG hα0 hα1 hm hW s hs
  have hz' : 0 < genZ (PXs G α x₀ C s) (Mlam G α y₀ C St s) := by
    rw [genZ_lam St hα0 hα1]; exact hz
  refine ⟨genState_isDensity _ (PXs_nonneg hα0 hα1 s) _
    (fun z => QInfo.PosSemidef.traceA (pureState_posSemidef _)) hz', ?_⟩
  have h : ∑ k, (mutualInfo (razMarg k (λ₀ s))).toReal ≤
      Real.logb 2 (expect St.ψ (1 ⊗ₖ TB G α y₀ C St s) /
        genZ (PXs G α x₀ C s) (Mlam G α y₀ C St s)) :=
    cellB (aW G α x₀ (oS C s)) (aW_nonneg _ hα0 hα1) (fun k => (hp k).1)
      (TB_psd St hα0 hα1 s) (aliceS C St s) (aliceS_psd St s)
      (fun x => one_sub_margOp_psd (rIn C) (St.alice x) s.2.1) St.ψ hz'
  rw [genZ_lam St hα0 hα1] at h
  exact h.trans (drop_reference hz (cell_refs hG hα0 hα1 hW s hs).2)

end MIPStar.BVY4.L42.XiX
