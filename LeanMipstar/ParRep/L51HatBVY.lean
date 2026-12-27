import LeanMipstar.ParRep.L51Hat

/-!
# `Â`, `B̂` form sub-POVMs (BVY `lem:anchorpr_main_lemma`, line 1610)

`SA r x a_i = ∑_{a | a_i, a_C} A_{ω,x}(a)`; then `A_{ω,x}(a_C) = ∑_{a_i} SA r x a_i`
(`opA_eq_sum_SA`), `Â_{r,x}(a_i) = A^{-1/2} SA A^{-1/2}`, `∑_{a_i} Â = Π_{A_{ω,x}(a_C)} ≤ 1`
(`sum_hatA`, `sum_hatA_le_one`), and the completion `hatAc` (adding `1 - Π` to one outcome) is a
POVM with the same statistics on `Φ̃_{r,x,y}` (`expect_phiT_hatAc_hatBc`).
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

namespace L51

open SkewReal BVYStates GammaReal Skew.SkewSetup

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  {n : ℕ} {C : Finset (Fin n)}

/-- `expect` is additive in the operator. -/
theorem expect_add_op (v : ιA × ιB → ℂ) (M N : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    expect v (M + N) = expect v M + expect v N := by
  simp [expect, add_mulVec, dotProduct_add]

/-- `∑_{a_i} ∑_{a | a_i = a_i, P a} f a = ∑_{a | P a} f a`. -/
theorem sum_fiber_coord {M : Type*} [AddCommMonoid M] (j : Fin n) (P : (Fin n → A) → Prop)
    [DecidablePred P] (f : (Fin n → A) → M) :
    ∑ ai : A, ∑ a with a j = ai ∧ P a, f a = ∑ a with P a, f a := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [ite_and]
  rw [Finset.sum_ite_eq]
  simp

section Alice

variable (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y)
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `SA r x a_i = ∑_{a | a_i, a_C} A_{ω,x}(a)` (main lemma, line 1610). -/
noncomputable def sA {i : COut C} (r : RR C X Y A B i) (x : X) (ai : A) : Matrix ιA ιA ℂ :=
  ∑ a with a i.1 = ai ∧ rIn C a = r.2.2.1, opAfull G α x₀ C St r x a

/-- `SB r y b_i = ∑_{b | b_i, b_C} B_{ω,y}(b)`. -/
noncomputable def sB {i : COut C} (r : RR C X Y A B i) (y : Y) (bi : B) : Matrix ιB ιB ℂ :=
  ∑ b with b i.1 = bi ∧ rIn C b = r.2.2.2, opBfull G α x₀ y₀ C St r y b

/-- `Â = A^{-1/2} SA A^{-1/2}`. -/
theorem hatA_eq {i : COut C} (r : RR C X Y A B i) (x : X) (ai : A) :
    hatA G α x₀ C St r x ai =
      pinvSqrt (opA G α x₀ C St r x) * sA G α x₀ St r x ai * pinvSqrt (opA G α x₀ C St r x) := by
  rw [hatA, sA, Finset.mul_sum, Finset.sum_mul]

/-- `B̂ = B^{-1/2} SB B^{-1/2}`. -/
theorem hatB_eq {i : COut C} (r : RR C X Y A B i) (y : Y) (bi : B) :
    hatB G α x₀ y₀ C St r y bi =
      pinvSqrt (opB G α x₀ y₀ C St r y) * sB G α x₀ y₀ St r y bi *
        pinvSqrt (opB G α x₀ y₀ C St r y) := by
  rw [hatB, sB, Finset.mul_sum, Finset.sum_mul]

/-- `A_{ω,x}(a_C) = ∑_{a_i} SA r x a_i`. -/
theorem opA_eq_sum_sA {i : COut C} (r : RR C X Y A B i) (x : X) :
    opA G α x₀ C St r x = ∑ ai, sA G α x₀ St r x ai := by
  rw [show (∑ ai, sA G α x₀ St r x ai) = ∑ a with rIn C a = r.2.2.1, opAfull G α x₀ C St r x a
    from sum_fiber_coord i.1 (fun a => rIn C a = r.2.2.1) _]
  simp only [opA, opAfull, avgOp, margOp, Finset.smul_sum]
  exact Finset.sum_comm

/-- `B_{ω,y}(b_C) = ∑_{b_i} SB r y b_i`. -/
theorem opB_eq_sum_sB {i : COut C} (r : RR C X Y A B i) (y : Y) :
    opB G α x₀ y₀ C St r y = ∑ bi, sB G α x₀ y₀ St r y bi := by
  rw [show (∑ bi, sB G α x₀ y₀ St r y bi) =
      ∑ b with rIn C b = r.2.2.2, opBfull G α x₀ y₀ C St r y b
    from sum_fiber_coord i.1 (fun b => rIn C b = r.2.2.2) _]
  simp only [opB, opBfull, avgOp, margOp, Finset.smul_sum]
  exact Finset.sum_comm

variable {G α x₀ y₀}

theorem sA_posSemidef (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (x : X)
    (ai : A) : (sA G α x₀ St r x ai).PosSemidef :=
  Matrix.posSemidef_sum _ fun a _ =>
    avgOp_posSemidef _ (pX_nonneg i.1 _ hα0 hα1 x) _ fun x' => (St.alice x').posSemidef a

theorem sB_posSemidef (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (y : Y)
    (bi : B) : (sB G α x₀ y₀ St r y bi).PosSemidef :=
  Matrix.posSemidef_sum _ fun b _ =>
    avgOp_posSemidef _ (qY_nonneg i.1 _ hα0 hα1 y) _ fun y' => (St.bob y').posSemidef b

theorem opA_posSemidef' (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (x : X) : (opA G α x₀ C St r x).PosSemidef := by
  rw [opA_eq_sum_sA]; exact Matrix.posSemidef_sum _ fun ai _ => sA_posSemidef St hα0 hα1 r x ai

theorem opB_posSemidef' (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (y : Y) : (opB G α x₀ y₀ C St r y).PosSemidef := by
  rw [opB_eq_sum_sB]; exact Matrix.posSemidef_sum _ fun bi _ => sB_posSemidef St hα0 hα1 r y bi

/-- A summand of a PSD family is below the sum. -/
theorem le_sum_of_posSemidef {κ Z : Type*} [Fintype κ] [Fintype Z] [DecidableEq Z]
    (F : Z → Matrix κ κ ℂ) (hF : ∀ z, (F z).PosSemidef) (z : Z) : F z ≤ ∑ w, F w := by
  rw [Matrix.le_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun w _ => hF w

theorem sA_le_opA (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (x : X)
    (ai : A) : sA G α x₀ St r x ai ≤ opA G α x₀ C St r x := by
  rw [opA_eq_sum_sA]; exact le_sum_of_posSemidef _ (sA_posSemidef St hα0 hα1 r x) ai

theorem sB_le_opB (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (y : Y)
    (bi : B) : sB G α x₀ y₀ St r y bi ≤ opB G α x₀ y₀ C St r y := by
  rw [opB_eq_sum_sB]; exact le_sum_of_posSemidef _ (sB_posSemidef St hα0 hα1 r y) bi

/-- Main lemma, line 1610: `∑_{a_i} Â_{r,x}(a_i) = Π_{A_{ω,x}(a_C)}`. -/
theorem sum_hatA {i : COut C} (r : RR C X Y A B i) (x : X) :
    ∑ ai, hatA G α x₀ C St r x ai = supportProj (opA G α x₀ C St r x) := by
  simp_rw [hatA_eq, ← Finset.sum_mul, ← Finset.mul_sum, ← opA_eq_sum_sA]; rfl

/-- Main lemma, line 1610: `∑_{b_i} B̂_{r,y}(b_i) = Π_{B_{ω,y}(b_C)}`. -/
theorem sum_hatB {i : COut C} (r : RR C X Y A B i) (y : Y) :
    ∑ bi, hatB G α x₀ y₀ C St r y bi = supportProj (opB G α x₀ y₀ C St r y) := by
  simp_rw [hatB_eq, ← Finset.sum_mul, ← Finset.mul_sum, ← opB_eq_sum_sB]; rfl

/-- Main lemma, line 1610: `∑_{a_i} Â_{r,x}(a_i) ≤ 1` (a sub-POVM). -/
theorem sum_hatA_le_one (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (x : X) : ∑ ai, hatA G α x₀ C St r x ai ≤ 1 := by
  rw [sum_hatA]; exact supportProj_le_one (opA_posSemidef' St hα0 hα1 r x)

/-- Main lemma, line 1610: `∑_{b_i} B̂_{r,y}(b_i) ≤ 1`. -/
theorem sum_hatB_le_one (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (y : Y) : ∑ bi, hatB G α x₀ y₀ C St r y bi ≤ 1 := by
  rw [sum_hatB]; exact supportProj_le_one (opB_posSemidef' St hα0 hα1 r y)

variable (G α x₀ y₀)

/-- The completion of `Â_{r,x}` to a POVM: `1 - Π` is added to the outcome `a₀`. -/
noncomputable def hatAc {i : COut C} (r : RR C X Y A B i) (x : X) (a₀ ai : A) :
    Matrix ιA ιA ℂ :=
  hatA G α x₀ C St r x ai + if ai = a₀ then 1 - supportProj (opA G α x₀ C St r x) else 0

/-- The completion of `B̂_{r,y}` to a POVM. -/
noncomputable def hatBc {i : COut C} (r : RR C X Y A B i) (y : Y) (b₀ bi : B) :
    Matrix ιB ιB ℂ :=
  hatB G α x₀ y₀ C St r y bi + if bi = b₀ then 1 - supportProj (opB G α x₀ y₀ C St r y) else 0

variable {G α x₀ y₀}

theorem hatAc_posSemidef (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (x : X) (a₀ ai : A) : (hatAc G α x₀ St r x a₀ ai).PosSemidef := by
  refine (hatA_posSemidef G hα0 hα1 x₀ St r x ai).add ?_
  split_ifs
  · exact Matrix.le_iff.1 (supportProj_le_one (opA_posSemidef' St hα0 hα1 r x))
  · exact PosSemidef.zero

theorem hatBc_posSemidef (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (y : Y) (b₀ bi : B) : (hatBc G α x₀ y₀ St r y b₀ bi).PosSemidef := by
  refine (hatB_posSemidef G hα0 hα1 x₀ y₀ St r y bi).add ?_
  split_ifs
  · exact Matrix.le_iff.1 (supportProj_le_one (opB_posSemidef' St hα0 hα1 r y))
  · exact PosSemidef.zero

/-- The completed `Â` sums to `1`. -/
theorem sum_hatAc {i : COut C} (r : RR C X Y A B i) (x : X) (a₀ : A) :
    ∑ ai, hatAc G α x₀ St r x a₀ ai = 1 := by
  simp only [hatAc]; rw [Finset.sum_add_distrib, sum_hatA, Finset.sum_ite_eq']; simp

/-- The completed `B̂` sums to `1`. -/
theorem sum_hatBc {i : COut C} (r : RR C X Y A B i) (y : Y) (b₀ : B) :
    ∑ bi, hatBc G α x₀ y₀ St r y b₀ bi = 1 := by
  simp only [hatBc]; rw [Finset.sum_add_distrib, sum_hatB, Finset.sum_ite_eq']; simp

/-- Completing `Â`, `B̂` to POVMs does not change the law on `Φ̃_{r,x,y}`. -/
theorem expect_phiT_hatAc_hatBc (hα0 : 0 < α) (hα1 : α < 1) {i : COut C}
    (r : RR C X Y A B i) (x : X) (y : Y) (a₀ ai : A) (b₀ bi : B) :
    expect (phiT G α x₀ y₀ C St r x y)
        (hatAc G α x₀ St r x a₀ ai ⊗ₖ hatBc G α x₀ y₀ St r y b₀ bi) =
      expect (phiT G α x₀ y₀ C St r x y)
        (hatA G α x₀ C St r x ai ⊗ₖ hatB G α x₀ y₀ C St r y bi) := by
  have hP := opA_posSemidef' (G := G) (x₀ := x₀) St hα0 hα1 r x
  have hQ := opB_posSemidef' (G := G) (x₀ := x₀) (y₀ := y₀) St hα0 hα1 r y
  have hL : ∀ N : Matrix ιB ιB ℂ, expect (phiT G α x₀ y₀ C St r x y)
      ((if ai = a₀ then 1 - supportProj (opA G α x₀ C St r x) else 0) ⊗ₖ N) = 0 := by
    intro N; split_ifs
    · exact expect_phiTilde_compl_left hP _ _ N
    · simp [expect]
  have hR : ∀ M : Matrix ιA ιA ℂ, expect (phiT G α x₀ y₀ C St r x y)
      (M ⊗ₖ (if bi = b₀ then 1 - supportProj (opB G α x₀ y₀ C St r y) else 0)) = 0 := by
    intro M; split_ifs
    · exact expect_phiTilde_compl_right _ hQ _ M
    · simp [expect]
  rw [hatAc, hatBc, add_kronecker, kronecker_add, kronecker_add, expect_add_op,
    expect_add_op, expect_add_op, hL, hL, hR]
  ring

end Alice

end L51

end BVY4

end MIPStar
