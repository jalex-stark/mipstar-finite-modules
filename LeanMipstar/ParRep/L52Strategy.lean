import LeanMipstar.ParRep.Section4Basic

/-!
# BVY line 1605: the strategies `S_r` of the proof of `thm:anchorpr_quantum`

For `i ∉ C`, `r = r_{-i}` and unitaries `U_{r,x}`, `V_{r,y}`, the proof of
`thm:anchorpr_quantum` (BVY lines 1704–1773) plays `G` with the state `Φ̃_{r,⊥,⊥}` and the
measurements `Ã_x(a) = U† Â_{r,x}(a) U`, `B̃_y(b) = V† B̂_{r,y}(b) V`, whose answer law is
`qLaw`. These operators are only sub-normalised: `∑_a Â_{r,x}(a) = P^{-1/2} P P^{-1/2}`, the
support projection of `P = A_{ω_{-i},x}(a_C)`, which is `≤ 1` but not `1` when `P` is singular.
We complete them to POVMs by giving the missing mass `1 - ∑_a Ã_x(a)` to a fixed answer, and show
that the resulting strategy's correlation dominates `qLaw` entrywise (`exists_strategy_ge_qLaw`).
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

namespace L52

open SkewReal BVYStates GammaReal Skew.SkewSetup

section PinvSqrt

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For `P ⪰ 0`, `P^{-1/2} P P^{-1/2} ≤ 1` (it is the support projection of `P`). -/
theorem pinvSqrt_mul_mul_le_one {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    pinvSqrt P * P * pinvSqrt P ≤ 1 := by
  have hsa : IsSelfAdjoint P := hP.isHermitian
  have hfin : (spectrum ℝ P).Finite := Matrix.finite_real_spectrum
  have h1 : pinvSqrt P * P = cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * t) P := by
    unfold pinvSqrt
    rw [cfc_mul (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (fun t : ℝ => t) P (hfin.continuousOn _)
      (hfin.continuousOn _), cfc_id' ℝ P]
  have h2 : pinvSqrt P * P * pinvSqrt P =
      cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * t * t ^ (-(1 / 2 : ℝ))) P := by
    rw [h1]
    unfold pinvSqrt
    rw [cfc_mul (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * t) (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) P
      (hfin.continuousOn _) (hfin.continuousOn _)]
  rw [h2]
  refine cfc_le_one _ P fun t ht => ?_
  have h0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP.nonneg ht
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · have : t ^ (-(1 / 2 : ℝ)) * t * t ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [mul_comm _ t, mul_assoc, ← Real.rpow_add h]
      norm_num
      rw [Real.rpow_neg_one, mul_inv_cancel₀ h.ne']
    rw [this]

end PinvSqrt

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `∑_{a | a_C} A_{ω,x}(a) = A_{ω,x}(a_C)`. -/
theorem sum_opAfull {i : COut C} (r : RR C X Y A B i) (x : X) :
    ∑ a with rIn C a = r.2.2.1, opAfull G α x₀ C St r x a = opA G α x₀ C St r x := by
  simp only [opAfull, opA, avgOp, margOp, Finset.smul_sum]
  exact Finset.sum_comm

/-- `∑_{b | b_C} B_{ω,y}(b) = B_{ω,y}(b_C)`. -/
theorem sum_opBfull {i : COut C} (r : RR C X Y A B i) (y : Y) :
    ∑ b with rIn C b = r.2.2.2, opBfull G α x₀ y₀ C St r y b = opB G α x₀ y₀ C St r y := by
  simp only [opBfull, opB, avgOp, margOp, Finset.smul_sum]
  exact Finset.sum_comm

omit [DecidableEq A] in
/-- Fibre sum: summing a filtered sum over the value of one coordinate. -/
theorem sum_fiber_coord {Z : Type*} [Fintype Z] [DecidableEq Z] {M : Type*} [AddCommMonoid M]
    (j : Fin n) (q : (Fin n → Z) → Prop) [DecidablePred q] (f : (Fin n → Z) → M) :
    ∑ z, ∑ a with a j = z ∧ q a, f a = ∑ a with q a, f a := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hq : q a
  · simp only [hq, and_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hq]

/-- `∑_{a_i} Â_{r,x}(a_i) = P^{-1/2} P P^{-1/2}` with `P = A_{ω,x}(a_C)`. -/
theorem sum_hatA {i : COut C} (r : RR C X Y A B i) (x : X) :
    ∑ ai, hatA G α x₀ C St r x ai =
      pinvSqrt (opA G α x₀ C St r x) * opA G α x₀ C St r x * pinvSqrt (opA G α x₀ C St r x) := by
  unfold hatA
  rw [sum_fiber_coord i.1 (fun a => rIn C a = r.2.2.1), ← sum_opAfull G α x₀ C St r x,
    Finset.mul_sum, Finset.sum_mul]

/-- `∑_{b_i} B̂_{r,y}(b_i) = P^{-1/2} P P^{-1/2}` with `P = B_{ω,y}(b_C)`. -/
theorem sum_hatB {i : COut C} (r : RR C X Y A B i) (y : Y) :
    ∑ bi, hatB G α x₀ y₀ C St r y bi =
      pinvSqrt (opB G α x₀ y₀ C St r y) * opB G α x₀ y₀ C St r y *
        pinvSqrt (opB G α x₀ y₀ C St r y) := by
  unfold hatB
  rw [sum_fiber_coord i.1 (fun b => rIn C b = r.2.2.2), ← sum_opBfull G α x₀ y₀ C St r y,
    Finset.mul_sum, Finset.sum_mul]

section Complete

variable {Ans : Type*} [Fintype Ans] [DecidableEq Ans] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The defect `1 - U† (∑_a F a) U` given to the answer `a₀`. -/
noncomputable def defect (F : Ans → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (a₀ a : Ans) :
    Matrix κ κ ℂ :=
  if a = a₀ then 1 - Uᴴ * (∑ a', F a') * U else 0

theorem defect_posSemidef {F : Ans → Matrix κ κ ℂ} {U : Matrix κ κ ℂ} (hU : Uᴴ * U = 1)
    (hS : ∑ a, F a ≤ 1) (a₀ a : Ans) : (defect F U a₀ a).PosSemidef := by
  unfold defect
  split_ifs
  · have h := (Matrix.le_iff.mp hS).conjTranspose_mul_mul_same U
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU] at h
  · exact PosSemidef.zero

/-- A sub-normalised family `F` (`F a ⪰ 0`, `∑ F ≤ 1`), conjugated by a unitary `U` and completed
to a POVM by giving the missing mass to `a₀`: `E a = U† F a U + [a = a₀] (1 - U† (∑ F) U)`. -/
noncomputable def completePOVM (F : Ans → Matrix κ κ ℂ) (hF : ∀ a, (F a).PosSemidef)
    (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1) (hS : ∑ a, F a ≤ 1) (a₀ : Ans) : POVM Ans κ where
  E a := Uᴴ * F a * U + defect F U a₀ a
  posSemidef a := ((hF a).conjTranspose_mul_mul_same U).add (defect_posSemidef hU hS a₀ a)
  sum_eq_one := by
    rw [Finset.sum_add_distrib]
    unfold defect
    rw [Finset.sum_ite_eq' Finset.univ a₀, if_pos (Finset.mem_univ _), ← Finset.sum_mul,
      ← Finset.mul_sum]
    abel

end Complete

/-- If `E' = E + D`, `F' = F + D'` with `E, F, D, D' ⪰ 0`, then
`Re ⟨φ| E ⊗ F |φ⟩ ≤ Re ⟨φ| E' ⊗ F' |φ⟩`. -/
theorem expect_kron_le_of_add {κA κB : Type*} [Fintype κA] [Fintype κB]
    {E D : Matrix κA κA ℂ} {F D' : Matrix κB κB ℂ} (hE : E.PosSemidef) (hD : D.PosSemidef)
    (hF : F.PosSemidef) (hD' : D'.PosSemidef) (φ : κA × κB → ℂ) :
    (star φ ⬝ᵥ ((E ⊗ₖ F) *ᵥ φ)).re ≤ (star φ ⬝ᵥ (((E + D) ⊗ₖ (F + D')) *ᵥ φ)).re := by
  classical
  rw [add_kronecker, kronecker_add, kronecker_add]
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have h1 := re_star_dotProduct_mulVec_nonneg (hE.kronecker hD') φ
  have h2 := re_star_dotProduct_mulVec_nonneg (hD.kronecker hF) φ
  have h3 := re_star_dotProduct_mulVec_nonneg (hD.kronecker hD') φ
  linarith

variable (hα0 : 0 < α) (hα1 : α < 1)

include hα0 hα1 in
/-- BVY line 1605, the strategy `S_r` for `G`: for `i ∉ C`, `r = r_{-i}` and unitaries
`U_{r,x}`, `V_{r,y}`, there is a strategy (on the same spaces) whose correlation dominates the
answer law `Q_{AB|r,x,y}` (`qLaw`) of the paper's sub-normalised measurements entrywise. -/
theorem exists_strategy_ge_qLaw {i : COut C} (r : RR C X Y A B i)
    (U : X → Matrix ιA ιA ℂ) (V : Y → Matrix ιB ιB ℂ) (hU : ∀ x, (U x)ᴴ * U x = 1)
    (hV : ∀ y, (V y)ᴴ * V y = 1) (a₀ : A) (b₀ : B) :
    ∃ S : QStrategy X Y A B ιA ιB, ∀ x y a b,
      qLaw G α x₀ y₀ C St r (U x) (V y) x y a b ≤ S.corr x y a b := by
  classical
  have hSA : ∀ x, ∑ a, hatA G α x₀ C St r x a ≤ 1 := fun x => by
    rw [sum_hatA]
    exact pinvSqrt_mul_mul_le_one
      (avgOp_posSemidef _ (pX_nonneg i.1 _ hα0 hα1 x) _ fun x' =>
        margOp_posSemidef _ _ (fun a => (St.alice x').posSemidef a) _)
  have hSB : ∀ y, ∑ b, hatB G α x₀ y₀ C St r y b ≤ 1 := fun y => by
    rw [sum_hatB]
    exact pinvSqrt_mul_mul_le_one
      (avgOp_posSemidef _ (qY_nonneg i.1 _ hα0 hα1 y) _ fun y' =>
        margOp_posSemidef _ _ (fun b => (St.bob y').posSemidef b) _)
  let alice : X → POVM A ιA := fun x =>
    completePOVM (hatA G α x₀ C St r x) (hatA_posSemidef G hα0 hα1 x₀ St r x) (U x) (hU x)
      (hSA x) a₀
  let bob : Y → POVM B ιB := fun y =>
    completePOVM (hatB G α x₀ y₀ C St r y) (hatB_posSemidef G hα0 hα1 x₀ y₀ St r y) (V y)
      (hV y) (hSB y) b₀
  by_cases hg : gam G α x₀ y₀ C St r x₀ y₀ = 0
  · refine ⟨⟨St.ψ, St.norm_ψ, alice, bob⟩, fun x y a b => ?_⟩
    have h0 : phiT G α x₀ y₀ C St r x₀ y₀ = 0 := by
      unfold phiT phiTilde
      unfold gam at hg
      rw [hg]
      simp
    have hq : qLaw G α x₀ y₀ C St r (U x) (V y) x y a b = 0 := by
      unfold qLaw expect
      rw [h0]
      simp
    rw [hq]
    exact (QStrategy.corr_isProb _).nonneg x y a b
  · have hn : star (phiT G α x₀ y₀ C St r x₀ y₀) ⬝ᵥ phiT G α x₀ y₀ C St r x₀ y₀ = 1 := by
      rw [dot_self_eq]
      unfold phiT
      rw [vnorm_phiTilde _ _ _ hg]
      simp
    refine ⟨⟨phiT G α x₀ y₀ C St r x₀ y₀, hn, alice, bob⟩, fun x y a b => ?_⟩
    unfold qLaw expect
    exact expect_kron_le_of_add
      ((hatA_posSemidef G hα0 hα1 x₀ St r x a).conjTranspose_mul_mul_same (U x))
      (defect_posSemidef (hU x) (hSA x) a₀ a)
      ((hatB_posSemidef G hα0 hα1 x₀ y₀ St r y b).conjTranspose_mul_mul_same (V y))
      (defect_posSemidef (hV y) (hSB y) b₀ b) _

end L52

end BVY4

end MIPStar
