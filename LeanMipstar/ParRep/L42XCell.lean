import LeanMipstar.ParRep.L42XQI
import LeanMipstar.ParRep.L42XOps
import LeanMipstar.ParRep.L43Link

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Sample cells for BVY claim:xi-change-x

Part of the proof of BVY `claim:xi-change-x` (anchoring paper, lines 1115–1165).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.BVY4.L42.XiX

open SkewReal BVYStates GammaReal QInfo Skew.SkewSetup L43

section Cell

variable {Y ιA ιB : Type} [Fintype Y] [DecidableEq Y] [Fintype ιA] [Fintype ιB]
  [DecidableEq ιA] [DecidableEq ιB] {n : ℕ}

/-- Helper `cellA` for BVY `claim:xi-change-x` (line 1115). -/
theorem cellA (p : Fin n → Y → ℝ) (hp0 : ∀ k y, 0 ≤ p k y) (hp1 : ∀ k, ∑ y, p k y = 1)
    {S : Matrix ιA ιA ℂ} (hS : S.PosSemidef) (F : (Fin n → Y) → Matrix ιB ιB ℂ)
    (hF : ∀ z, (F z).PosSemidef) (hF1 : ∀ z, (1 - F z).PosSemidef) (ψ : ιA × ιB → ℂ)
    (hZ : 0 < genZ (fun z => ∏ k, p k (z k))
      (fun z => traceB (pureState (phiState S (F z) ψ)))) :
    ∑ k, (mutualInfo (razMarg k (genState (fun z => ∏ k, p k (z k))
      (fun z => traceB (pureState (phiState S (F z) ψ)))))).toReal ≤
      Real.logb 2 (expect ψ (S ⊗ₖ 1) / genZ (fun z => ∏ k, p k (z k))
        (fun z => traceB (pureState (phiState S (F z) ψ)))) := by
  have h := genRazR p hp0 hp1 _ (fun z => QInfo.PosSemidef.traceB (pureState_posSemidef _))
    (traceB (pureState (phiState S 1 ψ))) (fun z => by
      rw [traceB_pure_sub S (hF z) (hF1 z)]
      exact QInfo.PosSemidef.traceB (pureState_posSemidef _)) hZ
  rwa [re_trace_traceB_pure hS PosSemidef.one] at h

/-- Helper `cellB` for BVY `claim:xi-change-x` (line 1115). -/
theorem cellB (p : Fin n → Y → ℝ) (hp0 : ∀ k y, 0 ≤ p k y) (hp1 : ∀ k, ∑ y, p k y = 1)
    {T : Matrix ιB ιB ℂ} (hT : T.PosSemidef) (F : (Fin n → Y) → Matrix ιA ιA ℂ)
    (hF : ∀ z, (F z).PosSemidef) (hF1 : ∀ z, (1 - F z).PosSemidef) (ψ : ιA × ιB → ℂ)
    (hZ : 0 < genZ (fun z => ∏ k, p k (z k))
      (fun z => traceA (pureState (phiState (F z) T ψ)))) :
    ∑ k, (mutualInfo (razMarg k (genState (fun z => ∏ k, p k (z k))
      (fun z => traceA (pureState (phiState (F z) T ψ)))))).toReal ≤
      Real.logb 2 (expect ψ (1 ⊗ₖ T) / genZ (fun z => ∏ k, p k (z k))
        (fun z => traceA (pureState (phiState (F z) T ψ)))) := by
  have h := genRazR p hp0 hp1 _ (fun z => QInfo.PosSemidef.traceA (pureState_posSemidef _))
    (traceA (pureState (phiState 1 T ψ))) (fun z => by
      rw [traceA_pure_sub T (hF z) (hF1 z)]
      exact QInfo.PosSemidef.traceA (pureState_posSemidef _)) hZ
  rwa [re_trace_traceA_pure PosSemidef.one hT] at h

end Cell

section Game

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))

/-- A sample `(T₀, Ω_{-C}, A_C, B_C)`. -/
abbrev Smp (C : Finset (Fin n)) (X Y A B : Type) :=
  ((CIn C → X × Y) × (COut C → X ⊕ Y)) × ((CIn C → A) × (CIn C → B))

/-- The full `Ω` of a sample. -/
def oS (s : Smp C X Y A B) : Fin n → Game.DBVal X Y := oOf C s.1.1 s.1.2

/-- Helper `oS_ins` for BVY `claim:xi-change-x` (line 1115). -/
theorem oS_ins {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i) (k : Fin n) :
    oS C (ins i o r) k = if k = i.1 then Sum.inl o else oFull x₀ C r k := by
  by_cases hk : k ∈ C
  · have hki : k ≠ i.1 := fun h => i.2 (h ▸ hk)
    rw [if_neg hki, oS, oFull, oOf, oOf, glue_of_mem C _ _ hk, glue_of_mem C _ _ hk]; rfl
  · rw [oS, oFull, oOf, oOf, glue_of_not_mem C _ _ hk, glue_of_not_mem C _ _ hk]
    by_cases h : k = i.1
    · rw [if_pos h]
      have : (⟨k, hk⟩ : COut C) = i := Subtype.ext h
      rw [this, ins_at]
    · rw [if_neg h]
      have hne : (⟨k, hk⟩ : COut C) ≠ i := fun e => h (congrArg Subtype.val e)
      have e1 := ins_ne i o r ⟨⟨k, hk⟩, hne⟩
      have e2 := ins_ne i (Sum.inl x₀ : X ⊕ Y) r ⟨⟨k, hk⟩, hne⟩
      simp only at e1 e2
      rw [e1, e2]

/-- Helper `aW_oS_ins` for BVY `claim:xi-change-x` (line 1115). -/
theorem aW_oS_ins {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i) (k : Fin n) (x : X) :
    aW G α x₀ (oS C (ins i o r)) k x =
      if k = i.1 then G.pXgivenDM α x₀ o x else aW G α x₀ (oFull x₀ C r) k x := by
  by_cases h : k = i.1
  · unfold aW; rw [oS_ins x₀ C o r k, if_pos h, if_pos h]
  · unfold aW; rw [oS_ins x₀ C o r k, if_neg h, if_neg h]

/-- Helper `bW_oS_ins` for BVY `claim:xi-change-x` (line 1115). -/
theorem bW_oS_ins {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i) (k : Fin n) (y : Y) :
    bW G α y₀ (oS C (ins i o r)) k y =
      if k = i.1 then G.pYgivenDM α y₀ o y else bW G α y₀ (oFull x₀ C r) k y := by
  by_cases h : k = i.1
  · unfold bW; rw [oS_ins x₀ C o r k, if_pos h, if_pos h]
  · unfold bW; rw [oS_ins x₀ C o r k, if_neg h, if_neg h]

/-- Helper `sum_noisy01` for BVY `claim:xi-change-x` (line 1115). -/
theorem sum_noisy01 {Z : Type} [Fintype Z] [DecidableEq Z] (z₀ m : Z) :
    ∑ z, Game.noisy α z₀ m z = 1 := by
  simp only [Game.noisy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]; ring

/-- Helper `sum_pXgivenDM01` for BVY `claim:xi-change-x` (line 1115). -/
theorem sum_pXgivenDM01 (o : X ⊕ Y) :
    ∑ x, G.pXgivenDM α x₀ o x = 0 ∨ ∑ x, G.pXgivenDM α x₀ o x = 1 := by
  rcases o with m | m
  · exact Or.inr (sum_noisy01 α x₀ m)
  · by_cases h : G.μY m = 0
    · left; simp only [Game.pXgivenDM, Game.condXY, h, div_zero, Finset.sum_const_zero]
    · exact Or.inr (G.sum_condXY h)

/-- Helper `sum_pYgivenDM01` for BVY `claim:xi-change-x` (line 1115). -/
theorem sum_pYgivenDM01 (o : X ⊕ Y) :
    ∑ y, G.pYgivenDM α y₀ o y = 0 ∨ ∑ y, G.pYgivenDM α y₀ o y = 1 := by
  rcases o with m | m
  · by_cases h : G.μX m = 0
    · left; simp only [Game.pYgivenDM, Game.condYX, h, div_zero, Finset.sum_const_zero]
    · exact Or.inr (G.sum_condYX h)
  · exact Or.inr (sum_noisy01 α y₀ m)

/-- Helper `sum_aW01` for BVY `claim:xi-change-x` (line 1115). -/
theorem sum_aW01 (o : Fin n → Game.DBVal X Y) (j : Fin n) :
    ∑ x, aW G α x₀ o j x = 0 ∨ ∑ x, aW G α x₀ o j x = 1 := by
  unfold aW
  rcases o j with w | p
  · exact sum_pXgivenDM01 G α x₀ w
  · right; simp

/-- Helper `sum_bW01` for BVY `claim:xi-change-x` (line 1115). -/
theorem sum_bW01 (o : Fin n → Game.DBVal X Y) (j : Fin n) :
    ∑ y, bW G α y₀ o j y = 0 ∨ ∑ y, bW G α y₀ o j y = 1 := by
  unfold bW
  rcases o j with w | p
  · exact sum_pYgivenDM01 G α y₀ w
  · right; simp

/-- Helper `prod01` for BVY `claim:xi-change-x` (line 1115). -/
theorem prod01 {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ j, f j = 0 ∨ f j = 1)
    (hne : ∏ j, f j ≠ 0) : ∀ j, f j = 1 := fun j =>
  (h j).resolve_left fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)

/-- Helper `uF_decomp` for BVY `claim:xi-change-x` (line 1115). -/
theorem uF_decomp (i : Fin n) (o : Fin n → Game.DBVal X Y) (φ : X → ℝ) (x : Fin n → X) :
    uF G α x₀ i o φ x = ∑ s, φ s * uF G α x₀ i o (fun z => if z = s then 1 else 0) x := by
  rw [uF_eq_mul]
  simp only [uF_eq_mul G α x₀ i o (fun z => if z = _ then 1 else 0) x]
  simp only [← mul_assoc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

/-- Helper `wF_eq_mulX` for BVY `claim:xi-change-x` (line 1115). -/
theorem wF_eq_mulX (i : Fin n) (o : Fin n → Game.DBVal X Y) (φ : Y → ℝ) (y : Fin n → Y) :
    wF G α y₀ i o φ y = φ (y i) * wF G α y₀ i o (fun _ => 1) y := by
  rw [wF, wF, ← prod_ite_eq_mul i (φ (y i))]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Helper `wF_decomp` for BVY `claim:xi-change-x` (line 1115). -/
theorem wF_decomp (i : Fin n) (o : Fin n → Game.DBVal X Y) (φ : Y → ℝ) (y : Fin n → Y) :
    wF G α y₀ i o φ y = ∑ s, φ s * wF G α y₀ i o (fun z => if z = s then 1 else 0) y := by
  rw [wF_eq_mulX]
  simp only [wF_eq_mulX G α y₀ i o (fun z => if z = _ then 1 else 0) y]
  simp only [← mul_assoc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

section Samples

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `P_{X | Ω = ω}` at a sample. -/
noncomputable def PXs (s : Smp C X Y A B) (x : Fin n → X) : ℝ :=
  ∏ k, aW G α x₀ (oS C s) k (x k)

/-- `P_{Y | Ω = ω}` at a sample. -/
noncomputable def PYs (s : Smp C X Y A B) (y : Fin n → Y) : ℝ :=
  ∏ k, bW G α y₀ (oS C s) k (y k)

/-- `A_𝐱(a_C)` at a sample. -/
noncomputable def aliceS (s : Smp C X Y A B) (x : Fin n → X) : Matrix ιA ιA ℂ :=
  margOp (rIn C) (St.alice x).E s.2.1

/-- `B_𝐲(b_C)` at a sample. -/
noncomputable def bobS (s : Smp C X Y A B) (y : Fin n → Y) : Matrix ιB ιB ℂ :=
  margOp (rIn C) (St.bob y).E s.2.2

/-- `A_ω(a_C)` at a sample. -/
noncomputable def SA (s : Smp C X Y A B) : Matrix ιA ιA ℂ :=
  avgOp (PXs G α x₀ C s) (aliceS C St s)

/-- `B_ω(b_C)` at a sample. -/
noncomputable def TB (s : Smp C X Y A B) : Matrix ιB ιB ℂ :=
  avgOp (PYs G α y₀ C s) (bobS C St s)

/-- The `E_A` cell operator of `ξ` at a sample. -/
noncomputable def Mxi (s : Smp C X Y A B) (y : Fin n → Y) : Matrix ιA ιA ℂ :=
  traceB (pureState (phiState (SA G α x₀ C St s) (bobS C St s y) St.ψ))

/-- The `E_B` cell operator of `λ` at a sample. -/
noncomputable def Mlam (s : Smp C X Y A B) (x : Fin n → X) : Matrix ιB ιB ℂ :=
  traceA (pureState (phiState (aliceS C St s x) (TB G α y₀ C St s) St.ψ))

variable {G α x₀ y₀ C}

/-- Helper `PXs_nonneg` for BVY `claim:xi-change-x` (line 1115). -/
theorem PXs_nonneg (hα0 : 0 < α) (hα1 : α < 1) (s : Smp C X Y A B) (x) : 0 ≤ PXs G α x₀ C s x :=
  Finset.prod_nonneg fun k _ => aW_nonneg _ hα0 hα1 _ _

/-- Helper `PYs_nonneg` for BVY `claim:xi-change-x` (line 1115). -/
theorem PYs_nonneg (hα0 : 0 < α) (hα1 : α < 1) (s : Smp C X Y A B) (y) : 0 ≤ PYs G α y₀ C s y :=
  Finset.prod_nonneg fun k _ => bW_nonneg _ hα0 hα1 _ _

/-- Helper `aliceS_psd` for BVY `claim:xi-change-x` (line 1115). -/
theorem aliceS_psd (s : Smp C X Y A B) (x) : (aliceS C St s x).PosSemidef :=
  margOp_posSemidef _ _ (fun a => (St.alice x).posSemidef a) _

/-- Helper `bobS_psd` for BVY `claim:xi-change-x` (line 1115). -/
theorem bobS_psd (s : Smp C X Y A B) (y) : (bobS C St s y).PosSemidef :=
  margOp_posSemidef _ _ (fun a => (St.bob y).posSemidef a) _

/-- Helper `SA_psd` for BVY `claim:xi-change-x` (line 1115). -/
theorem SA_psd (hα0 : 0 < α) (hα1 : α < 1) (s : Smp C X Y A B) : (SA G α x₀ C St s).PosSemidef :=
  avgOp_posSemidef _ (PXs_nonneg hα0 hα1 s) _ (aliceS_psd St s)

/-- Helper `TB_psd` for BVY `claim:xi-change-x` (line 1115). -/
theorem TB_psd (hα0 : 0 < α) (hα1 : α < 1) (s : Smp C X Y A B) : (TB G α y₀ C St s).PosSemidef :=
  avgOp_posSemidef _ (PYs_nonneg hα0 hα1 s) _ (bobS_psd St s)

/-- Helper `PXs_ins` for BVY `claim:xi-change-x` (line 1115). -/
theorem PXs_ins {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i) (x : Fin n → X) :
    PXs G α x₀ C (ins i o r) x = uF G α x₀ i.1 (oFull x₀ C r) (G.pXgivenDM α x₀ o) x := by
  unfold PXs uF
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [aW_oS_ins]

/-- Helper `PYs_ins` for BVY `claim:xi-change-x` (line 1115). -/
theorem PYs_ins {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i) (y : Fin n → Y) :
    PYs G α y₀ C (ins i o r) y = wF G α y₀ i.1 (oFull x₀ C r) (G.pYgivenDM α y₀ o) y := by
  unfold PYs wF
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [bW_oS_ins G α x₀ y₀]

/-- Helper `opAo_eq` for BVY `claim:xi-change-x` (line 1115). -/
theorem opAo_eq {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) :
    opAo G α x₀ C St r o = avgOp (G.pXgivenDM α x₀ o) (opA G α x₀ C St r) := by
  rcases o with x | y
  · simp only [opAo, opAbx, mixOp, avgOp, Game.pXgivenDM, Game.noisy]
    simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
      apply_ite (fun t : ℝ => (t : ℂ)), Complex.ofReal_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_comm]
  · rfl

/-- Helper `opBo_eq` for BVY `claim:xi-change-x` (line 1115). -/
theorem opBo_eq {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y) :
    opBo G α x₀ y₀ C St r o = avgOp (G.pYgivenDM α y₀ o) (opB G α x₀ y₀ C St r) := by
  rcases o with x | y
  · rfl
  · simp only [opBo, opBby, mixOp, avgOp, Game.pYgivenDM, Game.noisy]
    simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
      apply_ite (fun t : ℝ => (t : ℂ)), Complex.ofReal_zero, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_comm]

/-- Helper `SA_ins` for BVY `claim:xi-change-x` (line 1115). -/
theorem SA_ins (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i)
    (hZ : l43ZX (G := G) (α := α) (x₀ := x₀) C r = 1) :
    SA G α x₀ C St (ins i o r) = opAo G α x₀ C St r o := by
  have hP : ∀ x, PXs G α x₀ C (ins i o r) x =
      ∑ s, G.pXgivenDM α x₀ o s * pX G α x₀ i.1 (oFull x₀ C r) s x := fun x => by
    rw [PXs_ins, uF_decomp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← l43_pX_mul C hα0 hα1 r s x, hZ, mul_one]
  rw [opAo_eq, SA, avgOp, avgOp]
  simp only [hP, opA, avgOp]
  push_cast
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; rfl

/-- Helper `TB_ins` for BVY `claim:xi-change-x` (line 1115). -/
theorem TB_ins (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i)
    (hZ : l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r = 1) :
    TB G α y₀ C St (ins i o r) = opBo G α x₀ y₀ C St r o := by
  have hP : ∀ y, PYs G α y₀ C (ins i o r) y =
      ∑ s, G.pYgivenDM α y₀ o s * qY G α y₀ i.1 (oFull x₀ C r) s y := fun y => by
    rw [PYs_ins (x₀ := x₀), wF_decomp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← l43_qY_mul C hα0 hα1 r s y, hZ, mul_one]
  rw [opBo_eq, TB, avgOp, avgOp]
  simp only [hP, opB, avgOp]
  push_cast
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; rfl

/-- Helper `trMxi` for BVY `claim:xi-change-x` (line 1115). -/
theorem trMxi (hα0 : 0 < α) (hα1 : α < 1) (s : Smp C X Y A B) (z : Fin n → Y) :
    (Mxi G α x₀ C St s z).trace.re = expect St.ψ (SA G α x₀ C St s ⊗ₖ bobS C St s z) :=
  re_trace_traceB_pure (SA_psd St hα0 hα1 s) (bobS_psd St s z) St.ψ

/-- Helper `trMlam` for BVY `claim:xi-change-x` (line 1115). -/
theorem trMlam (hα0 : 0 < α) (hα1 : α < 1) (s : Smp C X Y A B) (z : Fin n → X) :
    (Mlam G α y₀ C St s z).trace.re = expect St.ψ (aliceS C St s z ⊗ₖ TB G α y₀ C St s) :=
  re_trace_traceA_pure (aliceS_psd St s z) (TB_psd St hα0 hα1 s) St.ψ

/-- Helper `genZ_xi` for BVY `claim:xi-change-x` (line 1115). -/
theorem genZ_xi (hα0 : 0 < α) (hα1 : α < 1) (s : Smp C X Y A B) :
    genZ (PYs G α y₀ C s) (Mxi G α x₀ C St s) =
      expect St.ψ (SA G α x₀ C St s ⊗ₖ TB G α y₀ C St s) := by
  rw [genZ, TB, expect_kron_avgOp]
  simp only [trMxi St hα0 hα1]

/-- Helper `genZ_lam` for BVY `claim:xi-change-x` (line 1115). -/
theorem genZ_lam (hα0 : 0 < α) (hα1 : α < 1) (s : Smp C X Y A B) :
    genZ (PXs G α x₀ C s) (Mlam G α y₀ C St s) =
      expect St.ψ (SA G α x₀ C St s ⊗ₖ TB G α y₀ C St s) := by
  rw [genZ, SA, expect_avgOp_kron]
  simp only [trMlam St hα0 hα1]

/-- Helper `xi_marg` for BVY `claim:xi-change-x` (line 1115). -/
theorem xi_marg (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i)
    (hZX : l43ZX (G := G) (α := α) (x₀ := x₀) C r = 1)
    (hZY : l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r = 1) :
    razMarg i.1 (genState (PYs G α y₀ C (ins i o r)) (Mxi G α x₀ C St (ins i o r))) =
      xiYE G α x₀ y₀ C St r o := by
  have hM : ∀ z, (Mxi G α x₀ C St (ins i o r) z).PosSemidef := fun z =>
    QInfo.PosSemidef.traceB (pureState_posSemidef _)
  have htr : ∀ z, (Mxi G α x₀ C St (ins i o r) z).trace.re =
      expect St.ψ (opAo G α x₀ C St r o ⊗ₖ bobC C St r z) := fun z => by
    rw [trMxi St hα0 hα1, SA_ins St hα0 hα1 o r hZX]; rfl
  have hMeq : ∀ z, Mxi G α x₀ C St (ins i o r) z =
      traceB (pureState (phiState (opAo G α x₀ C St r o) (bobC C St r z) St.ψ)) := fun z => by
    rw [Mxi, SA_ins St hα0 hα1 o r hZX]; rfl
  have hPq : ∀ y z, PYs G α y₀ C (ins i o r) z * (if z i.1 = y then 1 else 0) =
      G.pYgivenDM α y₀ o y * qY G α y₀ i.1 (oFull x₀ C r) y z := fun y z => by
    rw [show qY G α y₀ i.1 (oFull x₀ C r) y z = qY G α y₀ i.1 (oFull x₀ C r) y z *
      l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r by rw [hZY, mul_one],
      l43_qY_mul C hα0 hα1 r y z, PYs_ins (x₀ := x₀), wF_eq_mulX G α y₀ _ _ (G.pYgivenDM α y₀ o),
      wF_eq_mulX G α y₀ _ _ (fun z => if z = y then 1 else 0)]
    by_cases h : z i.1 = y
    · subst h; simp
    · simp [h]
  rw [razMarg_genState _ _ i.1 (fun y => G.pYgivenDM α y₀ o y)
    (fun y => qY G α y₀ i.1 (oFull x₀ C r) y) hPq (fun y z => qY_nonneg _ _ hα0 hα1 _ _) hM]
  simp only [htr]
  simp only [hMeq]
  unfold xiYE wYi xiEA condRedA
  congr 1
  congr 1
  funext y
  rw [opB, expect_kron_avgOp]
  rfl

/-- Helper `lam_marg` for BVY `claim:xi-change-x` (line 1115). -/
theorem lam_marg (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (o : X ⊕ Y) (r : RR C X Y A B i)
    (hZX : l43ZX (G := G) (α := α) (x₀ := x₀) C r = 1)
    (hZY : l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r = 1) :
    razMarg i.1 (genState (PXs G α x₀ C (ins i o r)) (Mlam G α y₀ C St (ins i o r))) =
      lamXE G α x₀ y₀ C St r o := by
  have hM : ∀ z, (Mlam G α y₀ C St (ins i o r) z).PosSemidef := fun z =>
    QInfo.PosSemidef.traceA (pureState_posSemidef _)
  have htr : ∀ z, (Mlam G α y₀ C St (ins i o r) z).trace.re =
      expect St.ψ (aliceC C St r z ⊗ₖ opBo G α x₀ y₀ C St r o) := fun z => by
    rw [trMlam St hα0 hα1, TB_ins St hα0 hα1 o r hZY]; rfl
  have hMeq : ∀ z, Mlam G α y₀ C St (ins i o r) z =
      traceA (pureState (phiState (aliceC C St r z) (opBo G α x₀ y₀ C St r o) St.ψ)) :=
    fun z => by rw [Mlam, TB_ins St hα0 hα1 o r hZY]; rfl
  have hPq : ∀ x z, PXs G α x₀ C (ins i o r) z * (if z i.1 = x then 1 else 0) =
      G.pXgivenDM α x₀ o x * pX G α x₀ i.1 (oFull x₀ C r) x z := fun x z => by
    rw [show pX G α x₀ i.1 (oFull x₀ C r) x z = pX G α x₀ i.1 (oFull x₀ C r) x z *
      l43ZX (G := G) (α := α) (x₀ := x₀) C r by rw [hZX, mul_one],
      l43_pX_mul C hα0 hα1 r x z, PXs_ins, uF_eq_mul G α x₀ _ _ (G.pXgivenDM α x₀ o),
      uF_eq_mul G α x₀ _ _ (fun z => if z = x then 1 else 0)]
    by_cases h : z i.1 = x
    · subst h; simp
    · simp [h]
  rw [razMarg_genState _ _ i.1 (fun x => G.pXgivenDM α x₀ o x)
    (fun x => pX G α x₀ i.1 (oFull x₀ C r) x) hPq (fun x z => pX_nonneg _ _ hα0 hα1 _ _) hM]
  simp only [htr]
  simp only [hMeq]
  unfold lamXE wXi lamEB condRedB
  congr 1
  congr 1
  funext x
  rw [opA, expect_avgOp_kron]
  rfl

end Samples

end Game

end MIPStar.BVY4.L42.XiX
