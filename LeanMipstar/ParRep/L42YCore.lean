import LeanMipstar.ParRep.L42Statements
import LeanMipstar.ParRep.Section4Basic
import LeanMipstar.QInfo.EntropyMI
import LeanMipstar.QInfo.EntropyPinsker

/-!
# Generic tools for BVY `claim:xi-change-y` (lines 1166–1262)

* `XiY.coe_sum`: the coercion `ℝ → EReal` commutes with finite sums.
* `XiY.cq_pinsker`: Pinsker's inequality averaged over a cq-state,
  `∑_y P(y) ‖ρ_y − ρ‖₁² / (2 ln 2) ≤ I(Y; E)_{∑ P(y) |y⟩⟨y| ⊗ ρ_y}` (BVY line 1180), allowing
  `ρ_y` to be arbitrary where `P(y) = 0`.
* `XiY.tv_chain`: the total variation estimate behind BVY line 1188,
  `‖P_{Ω_i Q_i R_{-i} | W_C} − P_{Ω_i Q_i} P_{R_{-i} | W_C}‖` bounded by the terms of
  `lem:classical_skew` (items 1, 2, 3), for a generic `Skew.SkewSetup`.
-/

open Matrix
open scoped Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42.XiY

open QInfo

/-- The coercion `ℝ → EReal` commutes with finite sums. -/
theorem coe_sum {Z : Type*} (s : Finset Z) (f : Z → ℝ) :
    ((∑ z ∈ s, f z : ℝ) : EReal) = ∑ z ∈ s, (f z : EReal) :=
  map_sum (⟨⟨((↑) : ℝ → EReal), EReal.coe_zero⟩, fun a b => EReal.coe_add a b⟩ : ℝ →+ EReal)
    f s

section CQ

variable {Z : Type} [Fintype Z] [DecidableEq Z] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- BVY line 1180 (Pinsker's inequality `eq:pinsker`, averaged over the classical register):
for a cq-state `∑_y P(y) |y⟩⟨y| ⊗ ρ_y` with `ρ_y` a density wherever `P(y) ≠ 0`,
`∑_y P(y) ‖ρ_y − ∑_{y'} P(y') ρ_{y'}‖₁² / (2 ln 2) ≤ I(Y; E)`. -/
theorem cq_pinsker {P : Z → ℝ} {ρ : Z → Matrix ι ι ℂ} (hP : ∀ z, 0 ≤ P z)
    (hP1 : ∑ z, P z = 1) (hρ : ∀ z, P z ≠ 0 → IsDensity (ρ z)) :
    ((∑ z, P z * traceNorm (ρ z - ∑ y, (P y : ℂ) • ρ y) ^ 2 / (2 * Real.log 2) : ℝ) : EReal) ≤
      mutualInfo (cqState P ρ) := by
  obtain ⟨z₀, hz₀⟩ : ∃ z, P z ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h] at hP1
  set ρ' : Z → Matrix ι ι ℂ := fun z => if P z = 0 then ρ z₀ else ρ z with hρ'
  have hsm : ∀ z, (P z : ℂ) • ρ' z = (P z : ℂ) • ρ z := by
    intro z
    by_cases h : P z = 0
    · simp [h]
    · simp [hρ', h]
  have hcq : cqState P ρ' = cqState P ρ := by
    unfold cqState
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : P z = 0
    · simp [h]
    · simp [hρ', h]
  have hσ : ∑ y, (P y : ℂ) • ρ' y = ∑ y, (P y : ℂ) • ρ y :=
    Finset.sum_congr rfl fun y _ => hsm y
  have hρd : ∀ z, IsDensity (ρ' z) := by
    intro z
    by_cases h : P z = 0
    · simp only [hρ', h, if_true]; exact hρ z₀ hz₀
    · simp only [hρ', h, if_false]; exact hρ z h
  have hσd : IsDensity (∑ y, (P y : ℂ) • ρ' y) :=
    IsDensity.sum (fun y _ => hP y) hP1 fun y _ => hρd y
  rw [← hcq, mutualInfo_cqState hP hP1 hρd, ← hσ]
  have hterm : ∀ z, P z * traceNorm (ρ z - ∑ y, (P y : ℂ) • ρ' y) ^ 2 / (2 * Real.log 2) =
      P z * (traceNorm (ρ' z - ∑ y, (P y : ℂ) • ρ' y) ^ 2 / (2 * Real.log 2)) := by
    intro z
    by_cases h : P z = 0
    · simp [h]
    · simp only [hρ', h, if_false]; ring
  simp only [hterm]
  rw [coe_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (relEnt_ge_pinsker (hρd z) hσd)
    (EReal.coe_nonneg.2 (hP z))

end CQ

section TV

open Skew Skew.SkewSetup

variable {ι O Q T0 V : Type*} [Fintype ι] [Fintype O] [Fintype Q] [Fintype T0] [Fintype V]
  [DecidableEq ι] [DecidableEq O] [DecidableEq Q] [DecidableEq T0] [DecidableEq V]
  {S : Skew.SkewSetup ι O Q T0 V}

/-- `‖P_{R_{-i}|Ωᵢ,W} − P_{R_{-i}|W}‖`, averaged over `Ωᵢ ∼ P_{Ωᵢ|W}`, against `P_{Ωᵢ}`:
the comparison law `P_{Ωᵢ R_{-i} | W}` versus `P_{Ωᵢ} P_{R_{-i} | W}`. -/
theorem tv_OR_le (hW : 0 < S.pW) (i : ι) :
    tvDist (fun p : O × Rm ι O T0 V i => S.hol.QTV (ins i p.1 p.2))
        (fun p => S.νO p.1 * ∑ o, S.hol.QTV (ins i o p.2)) ≤
      2 * tvDist (jointOf (S.lawO i) fun _ => S.condRQ i S.qbot)
          (jointOf (S.lawO i) (S.condRO i)) + tvDist (S.lawOQ i) S.νOQ := by
  set L : Rm ι O T0 V i → ℝ := fun r => ∑ o, S.hol.QTV (ins i o r)
  have hL0 : ∀ r, 0 ≤ L r := fun r => Finset.sum_nonneg fun o _ => HolSetup.QTV_nonneg hW _
  have hL1 : ∑ r, L r = 1 := by
    simp only [L]; rw [Finset.sum_comm]; exact sum_ins_QTV hW i
  have e1 : (fun p : O × Rm ι O T0 V i => S.hol.QTV (ins i p.1 p.2)) =
      jointOf (S.lawO i) (S.condRO i) := by
    funext p; exact (lawO_mul_condRO hW i p.1 p.2).symm
  have e2 : (fun p : O × Rm ι O T0 V i => S.νO p.1 * L p.2) = jointOf S.νO fun _ => L := rfl
  rw [e1, e2]
  set J1 := jointOf (S.lawO i) (S.condRO i)
  set J2 := jointOf (S.lawO i) fun _ => S.condRQ i S.qbot
  set J3 := jointOf (S.lawO i) fun _ => L
  have t1 := tvDist_triangle J1 J2 J3
  have t2 := tvDist_triangle J1 J3 (jointOf S.νO fun _ => L)
  have h23 : tvDist J2 J3 ≤ tvDist J2 J1 := by
    simp only [J2, J3]
    rw [tvDist_jointOf_right _ _ _ (lawO_nonneg hW i), ← Finset.sum_mul, sum_lawO hW i, one_mul]
    exact tvDist_condRQ_le hW i S.qbot
  have h34 : tvDist J3 (jointOf S.νO fun _ => L) ≤ tvDist (S.lawOQ i) S.νOQ :=
    (tvDist_jointOf_left_le _ _ _ (fun _ r => hL0 r) fun _ => hL1.le).trans
      (tvDist_lawO_νO hW i)
  rw [tvDist_comm J1 J2] at t1
  linarith

/-- BVY line 1188: `‖P_{ΩᵢQᵢR_{-i}|W} − P_{ΩᵢQᵢ} P_{R_{-i}|W}‖` is at most
`‖P_{ΩᵢQᵢR_{-i}|W} − P_{Ωᵢ R_{-i}|W} P_{Qᵢ|Ωᵢ}‖ + 2 ‖P_{Ωᵢ|W}P_{R|⊥⊥,W} − P_{Ωᵢ|W}P_{R|Ωᵢ,W}‖
+ ‖P_{ΩᵢQᵢ|W} − P_{ΩᵢQᵢ}‖` (the terms of `lem:classical_skew`, items 2, 3, 1). -/
theorem tv_chain (hW : 0 < S.pW) (i : ι) :
    tvDist (S.lawOQR i) (fun p => S.ν p.1.1 p.1.2 * ∑ o, S.hol.QTV (ins i o p.2)) ≤
      tvDist (S.lawOQR i) (S.lawB i) +
        2 * tvDist (jointOf (S.lawO i) fun _ => S.condRQ i S.qbot)
          (jointOf (S.lawO i) (S.condRO i)) + tvDist (S.lawOQ i) S.νOQ := by
  let e : (O × Rm ι O T0 V i) × Q ≃ (O × Q) × Rm ι O T0 V i :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hB : tvDist (S.lawB i) (fun p => S.ν p.1.1 p.1.2 * ∑ o, S.hol.QTV (ins i o p.2)) =
      tvDist (fun p : O × Rm ι O T0 V i => S.hol.QTV (ins i p.1 p.2))
        (fun p => S.νO p.1 * ∑ o, S.hol.QTV (ins i o p.2)) := by
    rw [← tvDist_comp_equiv e]
    have h1 : S.lawB i ∘ e = jointOf (fun p : O × Rm ι O T0 V i => S.hol.QTV (ins i p.1 p.2))
        (fun p q => S.κ p.1 q) := rfl
    have h2 : (fun p : (O × Q) × Rm ι O T0 V i =>
        S.ν p.1.1 p.1.2 * ∑ o, S.hol.QTV (ins i o p.2)) ∘ e =
        jointOf (fun p : O × Rm ι O T0 V i => S.νO p.1 * ∑ o, S.hol.QTV (ins i o p.2))
          (fun p q => S.κ p.1 q) := by
      funext x
      simp only [Function.comp, e, Equiv.coe_fn_mk, jointOf, ← S.νO_mul_κ]
      ring
    rw [h1, h2]
    exact tvDist_jointOf_left _ _ _ (fun p q => S.κ_nonneg p.1 q) fun p => S.sum_κ p.1
  have t := tvDist_triangle (S.lawOQR i) (S.lawB i)
    (fun p => S.ν p.1.1 p.1.2 * ∑ o, S.hol.QTV (ins i o p.2))
  rw [hB] at t
  have := tv_OR_le hW i
  linarith

end TV

end MIPStar.BVY4.L42.XiY
