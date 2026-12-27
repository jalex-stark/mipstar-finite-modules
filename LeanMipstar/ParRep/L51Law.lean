import LeanMipstar.ParRep.L51HatBVY

/-!
# The conditional answer law of BVY `lem:anchorpr_main_lemma` (lines 1594–1703)

`eAB r x y a_i b_i = ⟨ψ| SA_{r,x}(a_i) ⊗ SB_{r,y}(b_i) |ψ⟩` and
`pCond r x y a_i b_i = ⟨Φ̃_{r,x,y}| Â_{r,x}(a_i) ⊗ B̂_{r,y}(b_i) |Φ̃_{r,x,y}⟩`.
The paper's claim (line 1610) is `pCond = P_{A_i B_i | X_i Y_i R_{-i}, W_C}`; here:

* `pCond_eq`: `pCond = γ⁻² eAB`, `gam_sq_eq`: `γ² = ∑ eAB`, so `∑ pCond ≤ 1`;
* `eAB_eq`: `eAB = 𝔼_{X | ω, X_i = x} 𝔼_{Y | ω, Y_i = y} P(A_i A_C B_i B_C = … | X, Y)`.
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

/-- `expect` is additive over finite sums of operators. -/
theorem expect_sum_op {κ : Type*} [Fintype κ] (v : ιA × ιB → ℂ)
    (M : κ → Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    expect v (∑ k, M k) = ∑ k, expect v (M k) := by
  simp only [expect, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

/-- A filtered sum of operators is an `avgOp` with indicator weights. -/
theorem sum_filter_eq_avgOp {Ξ : Type*} [Fintype Ξ] {κ : Type*} [Fintype κ]
    (P : Ξ → Prop) [DecidablePred P] (F : Ξ → Matrix κ κ ℂ) :
    ∑ ξ with P ξ, F ξ = avgOp (fun ξ => if P ξ then 1 else 0) F := by
  rw [avgOp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  split_ifs <;> simp

/-- Move an outer sum past three inner ones. -/
theorem l51_sum_swap3 {P α₁ α₂ α₃ : Type*} [Fintype P] [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (F : P → α₁ → α₂ → α₃ → ℝ) :
    ∑ p, ∑ a, ∑ b, ∑ c, F p a b c = ∑ a, ∑ b, ∑ c, ∑ p, F p a b c := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- Move an outer sum past four inner ones. -/
theorem l51_sum_swap4 {P α₁ α₂ α₃ α₄ : Type*} [Fintype P] [Fintype α₁] [Fintype α₂]
    [Fintype α₃] [Fintype α₄] (F : P → α₁ → α₂ → α₃ → α₄ → ℝ) :
    ∑ p, ∑ a, ∑ b, ∑ c, ∑ d, F p a b c d = ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, F p a b c d := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  exact l51_sum_swap3 _

/-- Move an outer sum past five inner ones. -/
theorem l51_sum_swap5 {P α₁ α₂ α₃ α₄ α₅ : Type*} [Fintype P] [Fintype α₁] [Fintype α₂]
    [Fintype α₃] [Fintype α₄] [Fintype α₅] (F : P → α₁ → α₂ → α₃ → α₄ → α₅ → ℝ) :
    ∑ p, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F p a b c d e = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ p, F p a b c d e := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  exact l51_sum_swap4 _

/-- Collapse the sums over `a_i, b_i` against the indicator `a = a_i, b = b_i`. -/
theorem l51_sum_collapse {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq A']
    [DecidableEq B'] (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (a₀ : A') (b₀ : B')
    (F : ℝ) :
    ∑ a, ∑ b, (if P ∧ Q ∧ a₀ = a ∧ b₀ = b ∧ R then F else 0) = if P ∧ Q ∧ R then F else 0 := by
  have h : ∀ a b, (if P ∧ Q ∧ a₀ = a ∧ b₀ = b ∧ R then F else 0) =
      if b₀ = b then (if a₀ = a then (if P ∧ Q ∧ R then F else 0) else 0) else 0 := by
    intro a b
    by_cases ha : a₀ = a <;> by_cases hb : b₀ = b <;> simp [ha, hb]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]

section Law

variable (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y)
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `⟨ψ| SA_{r,x}(a_i) ⊗ SB_{r,y}(b_i) |ψ⟩`, the unnormalised answer law (line 1610). -/
noncomputable def eAB {i : COut C} (r : RR C X Y A B i) (x : X) (y : Y) (ai : A) (bi : B) :
    ℝ :=
  expect St.ψ (sA G α x₀ St r x ai ⊗ₖ sB G α x₀ y₀ St r y bi)

/-- `⟨Φ̃_{r,x,y}| Â_{r,x}(a_i) ⊗ B̂_{r,y}(b_i) |Φ̃_{r,x,y}⟩` (main lemma, line 1610). -/
noncomputable def pCond {i : COut C} (r : RR C X Y A B i) (x : X) (y : Y) (ai : A) (bi : B) :
    ℝ :=
  expect (phiT G α x₀ y₀ C St r x y) (hatA G α x₀ C St r x ai ⊗ₖ hatB G α x₀ y₀ C St r y bi)

/-- The law of `(A_i, A_C, B_i, B_C)` given full questions, restricted to the event
`A_i = a_i, A_C = a_C, B_i = b_i, B_C = b_C` (`a_C, b_C` read off `r`). -/
noncomputable def margAB {i : COut C} (r : RR C X Y A B i) (xs : Fin n → X) (ys : Fin n → Y)
    (ai : A) (bi : B) : ℝ :=
  ∑ a, ∑ b, if (a i.1 = ai ∧ rIn C a = r.2.2.1) ∧ (b i.1 = bi ∧ rIn C b = r.2.2.2) then
    St.corr xs ys a b else 0

/-- `eAB = 𝔼_{X | ω, X_i = x} 𝔼_{Y | ω, Y_i = y} margAB` (by `claim:abxy`). -/
theorem eAB_eq {i : COut C} (r : RR C X Y A B i) (x : X) (y : Y) (ai : A) (bi : B) :
    eAB G α x₀ y₀ St r x y ai bi = ∑ xs, ∑ ys,
      pX G α x₀ i.1 (oFull x₀ C r) x xs * qY G α y₀ i.1 (oFull x₀ C r) y ys *
        margAB St r xs ys ai bi := by
  have hA : sA G α x₀ St r x ai = avgOp (pX G α x₀ i.1 (oFull x₀ C r) x) fun xs =>
      ∑ a with a i.1 = ai ∧ rIn C a = r.2.2.1, (St.alice xs).E a := by
    simp only [sA, opAfull, avgOp, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hB : sB G α x₀ y₀ St r y bi = avgOp (qY G α y₀ i.1 (oFull x₀ C r) y) fun ys =>
      ∑ b with b i.1 = bi ∧ rIn C b = r.2.2.2, (St.bob ys).E b := by
    simp only [sB, opBfull, avgOp, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [eAB, hA, hB, expect_avgOp]
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun ys _ => ?_
  rw [sum_filter_eq_avgOp, sum_filter_eq_avgOp, expect_avgOp, margAB]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have he : expect St.ψ ((St.alice xs).E a ⊗ₖ (St.bob ys).E b) = St.corr xs ys a b := rfl
  rw [he]
  by_cases ha : a i.1 = ai ∧ rIn C a = r.2.2.1 <;>
    by_cases hb : b i.1 = bi ∧ rIn C b = r.2.2.2 <;> simp [ha, hb]

variable {G α x₀ y₀}

theorem margAB_nonneg {i : COut C} (r : RR C X Y A B i) (xs ys) (ai : A) (bi : B) :
    0 ≤ margAB St r xs ys ai bi :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs
    · exact St.corr_isProb.nonneg _ _ _ _
    · exact le_rfl

theorem eAB_nonneg (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (x : X)
    (y : Y) (ai : A) (bi : B) : 0 ≤ eAB G α x₀ y₀ St r x y ai bi := by
  rw [eAB_eq]
  exact Finset.sum_nonneg fun xs _ => Finset.sum_nonneg fun ys _ =>
    mul_nonneg (mul_nonneg (pX_nonneg _ _ hα0 hα1 x xs) (qY_nonneg _ _ hα0 hα1 y ys))
      (margAB_nonneg St r xs ys ai bi)

/-- Line 1610: `⟨Φ̃| Â ⊗ B̂ |Φ̃⟩ = γ⁻² ⟨ψ| SA ⊗ SB |ψ⟩`. -/
theorem pCond_eq (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (x : X)
    (y : Y) (ai : A) (bi : B) :
    pCond G α x₀ y₀ St r x y ai bi =
      (gam G α x₀ y₀ C St r x y)⁻¹ ^ 2 * eAB G α x₀ y₀ St r x y ai bi := by
  rw [pCond, hatA_eq, hatB_eq]
  exact expect_phiTilde_pinv (opA_posSemidef' St hα0 hα1 r x)
    (opB_posSemidef' (G := G) (x₀ := x₀) St hα0 hα1 r y) (sA_posSemidef St hα0 hα1 r x ai)
    (sB_posSemidef St hα0 hα1 r y bi) (sA_le_opA St hα0 hα1 r x ai)
    (sB_le_opB St hα0 hα1 r y bi) _

/-- `γ_{r,x,y}² = ∑_{a_i, b_i} ⟨ψ| SA ⊗ SB |ψ⟩`. -/
theorem gam_sq_eq (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (x : X)
    (y : Y) : gam G α x₀ y₀ C St r x y ^ 2 = ∑ ai, ∑ bi, eAB G α x₀ y₀ St r x y ai bi := by
  rw [gam, gammaN_sq (opA_posSemidef' St hα0 hα1 r x)
    (opB_posSemidef' (G := G) (x₀ := x₀) St hα0 hα1 r y), opA_eq_sum_sA, opB_eq_sum_sB,
    sum_kron, expect_sum_op]
  refine Finset.sum_congr rfl fun ai _ => ?_
  rw [kron_sum, expect_sum_op]
  rfl

theorem pCond_nonneg (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (x : X)
    (y : Y) (ai : A) (bi : B) : 0 ≤ pCond G α x₀ y₀ St r x y ai bi := by
  rw [pCond_eq St hα0 hα1]
  exact mul_nonneg (by positivity) (eAB_nonneg St hα0 hα1 r x y ai bi)

/-- `∑_{a_i, b_i} pCond ≤ 1` (`= 1` when `γ ≠ 0`). -/
theorem sum_pCond_le (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (x : X)
    (y : Y) : ∑ ai, ∑ bi, pCond G α x₀ y₀ St r x y ai bi ≤ 1 := by
  simp only [pCond_eq St hα0 hα1, ← Finset.mul_sum]
  rw [← gam_sq_eq St hα0 hα1, inv_pow]
  by_cases h : gam G α x₀ y₀ C St r x y ^ 2 = 0
  · rw [h]; simp
  · rw [inv_mul_cancel₀ h]

/-- If `γ = 0` then every `eAB` vanishes. -/
theorem eAB_eq_zero_of_gam (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (x : X) (y : Y) (h : gam G α x₀ y₀ C St r x y = 0) (ai : A) (bi : B) :
    eAB G α x₀ y₀ St r x y ai bi = 0 := by
  have hs : ∑ ai, ∑ bi, eAB G α x₀ y₀ St r x y ai bi = 0 := by
    rw [← gam_sq_eq St hα0 hα1, h]; simp
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun ai _ => Finset.sum_nonneg fun bi _ =>
    eAB_nonneg St hα0 hα1 r x y ai bi).1 hs ai (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun bi _ =>
    eAB_nonneg St hα0 hα1 r x y ai bi).1 h1 bi (Finset.mem_univ _)

/-! ### The joint law `P_{X_i Y_i R_{-i} A_i B_i | W_C}` -/

/-- The conditions on `(T₀, Ω_{-C∪i})` in `lawFull` say exactly that `Ω_{-i} = oFull r`. -/
theorem cond_iff_oFull {i : COut C} (r : RR C X Y A B i) (ω : Fin n → X ⊕ Y)
    (xs : Fin n → X) (ys : Fin n → Y) :
    (r.1 = (fun c => (xs c.1, ys c.1)) ∧ ∀ j : {j : COut C // j ≠ i}, r.2.1 j = ω j.1.1) ↔
      ∀ j, j ≠ i.1 → Game.omegaOf C ω xs ys j = oFull x₀ C r j := by
  have hF : ∀ j (hj : j ∈ C), oFull x₀ C r j = Sum.inr (r.1 ⟨j, hj⟩) := fun j hj => by
    simp only [oFull, oOf, glue_of_mem C _ _ hj]
  have hG' : ∀ j (hj : j ∉ C) (hji : j ≠ i.1), oFull x₀ C r j =
      Sum.inl (r.2.1 ⟨⟨j, hj⟩, fun h => hji (congrArg Subtype.val h)⟩) := fun j hj hji => by
    simp only [oFull, oOf, glue_of_not_mem C _ _ hj]
    exact congrArg _ (ins_ne i (Sum.inl x₀) r ⟨⟨j, hj⟩, fun h => hji (congrArg Subtype.val h)⟩)
  constructor
  · rintro ⟨h1, h2⟩ j hji
    by_cases hj : j ∈ C
    · rw [hF j hj, h1]; simp [Game.omegaOf, hj]
    · rw [hG' j hj hji, h2]; simp [Game.omegaOf, hj]
  · intro h
    refine ⟨funext fun c => ?_, fun j => ?_⟩
    · have hci : c.1 ≠ i.1 := fun e => i.2 (e ▸ c.2)
      have := h c.1 hci
      rw [hF c.1 c.2] at this
      simp only [Game.omegaOf, c.2, ↓reduceIte, Sum.inr.injEq] at this
      exact this.symm
    · have hji : j.1.1 ≠ i.1 := fun e => j.2 (Subtype.ext e)
      have := h j.1.1 hji
      rw [hG' j.1.1 j.1.2 hji] at this
      simp only [Game.omegaOf, j.1.2, ↓reduceIte, Sum.inl.injEq] at this
      exact this.symm

/-- Under the conditions of `lawFull`, `𝟙[W_C]` is read off `r`. -/
theorem winC_eq_fr (t : CIn C → X × Y) (v : (CIn C → A) × (CIn C → B)) (xs : Fin n → X)
    (ys : Fin n → Y) (as : Fin n → A) (bs : Fin n → B) (ht : t = fun c => (xs c.1, ys c.1))
    (hv : v = (rIn C as, rIn C bs)) : winC C G xs ys as bs = fr C G t v := by
  subst ht hv
  unfold fr winC
  exact if_congr ⟨fun h c => h c.1 c.2, fun h j hj => h ⟨j, hj⟩⟩ rfl rfl

theorem uF_eq_mul_pX (hα0 : 0 < α) (hα1 : α < 1) (i : Fin n) (o : Fin n → Game.DBVal X Y)
    (s : X) (xs : Fin n → X) :
    uF G α x₀ i o (fun z => if z = s then 1 else 0) xs =
      (∑ x', uF G α x₀ i o (fun z => if z = s then 1 else 0) x') * pX G α x₀ i o s xs := by
  have hu : ∀ x, 0 ≤ uF G α x₀ i o (fun z => if z = s then 1 else 0) x := fun x =>
    Finset.prod_nonneg fun j _ => by
      split_ifs
      · dsimp only; split_ifs <;> norm_num
      · exact aW_nonneg o hα0 hα1 j _
  by_cases hD : ∑ x', uF G α x₀ i o (fun z => if z = s then 1 else 0) x' = 0
  · rw [hD, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hu x).1 hD xs (Finset.mem_univ _)
  · rw [pX]; field_simp

theorem wF_eq_mul_qY (hα0 : 0 < α) (hα1 : α < 1) (i : Fin n) (o : Fin n → Game.DBVal X Y)
    (s : Y) (ys : Fin n → Y) :
    wF G α y₀ i o (fun z => if z = s then 1 else 0) ys =
      (∑ y', wF G α y₀ i o (fun z => if z = s then 1 else 0) y') * qY G α y₀ i o s ys := by
  have hu : ∀ y, 0 ≤ wF G α y₀ i o (fun z => if z = s then 1 else 0) y := fun y =>
    Finset.prod_nonneg fun j _ => by
      split_ifs
      · dsimp only; split_ifs <;> norm_num
      · exact bW_nonneg o hα0 hα1 j _
  by_cases hD : ∑ y', wF G α y₀ i o (fun z => if z = s then 1 else 0) y' = 0
  · rw [hD, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hu y).1 hD ys (Finset.mem_univ _)
  · rw [qY]; field_simp

variable (G α x₀ y₀) in
/-- The factor `κ` with `P_{X_i Y_i R_{-i} A_i B_i | W_C} = κ · eAB` (line 1648). -/
noncomputable def kFac (i : COut C) (x : X) (y : Y) (r : RR C X Y A B i) : ℝ :=
  fr C G r.1 r.2.2 * cF G α x₀ y₀ C i.1 (oFull x₀ C r) (G.μ x y) *
    (∑ xs, uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = x then 1 else 0) xs) *
    (∑ ys, wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y then 1 else 0) ys) /
    probWC C G α x₀ y₀ St.corr

/-- The factorisation behind line 1648: `P_{X_i Y_i R_{-i} A_i B_i | W_C} = κ(x, y, r) eAB`. -/
theorem lawFull_eq_kFac_mul (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (i : COut C) (x : X) (y : Y) (r : RR C X Y A B i) (ai : A) (bi : B) :
    lawFull G α x₀ y₀ C St i ((x, y), r, (ai, bi)) =
      kFac G α x₀ y₀ St i x y r * eAB G α x₀ y₀ St r x y ai bi := by
  have hsum := sum_omega_eq (C := C) (i := i.1) (o := oFull x₀ C r) hG hα0 hα1 (hXY x y)
    (G.μ x y) (fun z => if z = x then 1 else 0) (fun z => if z = y then 1 else 0)
    (hfac_XY hG hα0 hα1 x y)
  have hΩ : ∀ (xs : Fin n → X) (ys : Fin n → Y) (as : Fin n → A) (bs : Fin n → B) ω,
      (if xs i.1 = x ∧ ys i.1 = y ∧ as i.1 = ai ∧ bs i.1 = bi ∧
          r.1 = (fun c => (xs c.1, ys c.1)) ∧ (∀ j, r.2.1 j = ω j.1.1) ∧
          r.2.2 = (rIn C as, rIn C bs) then
        G.bigP α x₀ y₀ St.corr ω xs ys as bs * winC C G xs ys as bs else 0) =
      (if (as i.1 = ai ∧ rIn C as = r.2.2.1) ∧ (bs i.1 = bi ∧ rIn C bs = r.2.2.2) then
        fr C G r.1 r.2.2 * St.corr xs ys as bs else 0) *
      (if (∀ j, j ≠ i.1 → Game.omegaOf C ω xs ys j = oFull x₀ C r j) then
        hXY x y (ω i.1) (xs i.1) (ys i.1) * ∏ j, G.pHat α x₀ y₀ (ω j) (xs j) (ys j) else 0) := by
    intro xs ys as bs ω
    by_cases hT : r.1 = (fun c => (xs c.1, ys c.1)) ∧
        ∀ j : {j : COut C // j ≠ i}, r.2.1 j = ω j.1.1
    · rw [if_pos ((cond_iff_oFull r ω xs ys).1 hT)]
      by_cases hab : (as i.1 = ai ∧ rIn C as = r.2.2.1) ∧ (bs i.1 = bi ∧ rIn C bs = r.2.2.2)
      · have hv : r.2.2 = (rIn C as, rIn C bs) := Prod.ext hab.1.2.symm hab.2.2.symm
        rw [winC_eq_fr r.1 r.2.2 xs ys as bs hT.1 hv, if_pos hab]
        by_cases hq : xs i.1 = x ∧ ys i.1 = y
        · rw [if_pos ⟨hq.1, hq.2, hab.1.1, hab.2.1, hT.1, hT.2, hv⟩]
          simp only [hXY, if_pos hq, Game.bigP]
          ring
        · rw [if_neg (fun h => hq ⟨h.1, h.2.1⟩)]
          simp only [hXY, if_neg hq]
          ring
      · rw [if_neg (fun h => hab ⟨⟨h.2.2.1, (congrArg Prod.fst h.2.2.2.2.2.2).symm⟩,
          ⟨h.2.2.2.1, (congrArg Prod.snd h.2.2.2.2.2.2).symm⟩⟩), if_neg hab, zero_mul]
    · rw [if_neg (fun h => hT ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩),
        if_neg (fun h => hT ((cond_iff_oFull r ω xs ys).2 h)), mul_zero]
  rw [lawFull, kFac, div_mul_eq_mul_div]
  congr 1
  dsimp only
  rw [l51_sum_swap4, eAB_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ys _ => ?_
  simp only [hΩ, ← Finset.mul_sum, hsum]
  rw [uF_eq_mul_pX hα0 hα1, wF_eq_mul_qY hα0 hα1, margAB]
  generalize (∑ x', uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = x then 1 else 0) x') = DA
  generalize (∑ y', wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y then 1 else 0) y') = DB
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun as _ => Finset.sum_congr rfl fun bs _ => ?_
  split_ifs <;> ring

/-- `P_{X_i Y_i R_{-i} A_i B_i | W_C} = P_{X_i Y_i R_{-i} | W_C} · pCond` (lines 1610, 1648). -/
theorem lawFull_eq_mul_pCond (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (i : COut C) (x : X) (y : Y) (r : RR C X Y A B i) (ai : A) (bi : B) :
    lawFull G α x₀ y₀ C St i ((x, y), r, (ai, bi)) =
      (∑ a', ∑ b', lawFull G α x₀ y₀ C St i ((x, y), r, (a', b'))) *
        pCond G α x₀ y₀ St r x y ai bi := by
  simp only [lawFull_eq_kFac_mul St hG hα0 hα1, ← Finset.mul_sum]
  rw [← gam_sq_eq St hα0 hα1, pCond_eq St hα0 hα1]
  by_cases h : gam G α x₀ y₀ C St r x y = 0
  · rw [eAB_eq_zero_of_gam St hα0 hα1 r x y h]; simp
  · field_simp

/-- `Ω_{-C} = (T₀, ω_{-i})` with `Ω_i = o`, read off the full tuple. -/
theorem omegaOf_eq_oOf_iff {i : COut C} (r : RR C X Y A B i) (o : X ⊕ Y)
    (ω : Fin n → X ⊕ Y) (xs : Fin n → X) (ys : Fin n → Y) :
    Game.omegaOf C ω xs ys = oOf C r.1 (ins i o r).1.2 ↔
      (r.1 = (fun c => (xs c.1, ys c.1)) ∧ ∀ j : {j : COut C // j ≠ i}, r.2.1 j = ω j.1.1) ∧
        ω i.1 = o := by
  constructor
  · intro h
    have h' := congrFun h
    refine ⟨⟨funext fun c => ?_, fun j => ?_⟩, ?_⟩
    · have := h' c.1
      simp only [Game.omegaOf, c.2, ↓reduceIte, oOf, glue_of_mem C _ _ c.2,
        Sum.inr.injEq] at this
      exact this.symm
    · have := h' j.1.1
      simp only [Game.omegaOf, j.1.2, ↓reduceIte, oOf, glue_of_not_mem C _ _ j.1.2,
        Sum.inl.injEq] at this
      rw [this]
      exact (ins_ne i o r j).symm
    · have := h' i.1
      simp only [Game.omegaOf, i.2, ↓reduceIte, oOf, glue_of_not_mem C _ _ i.2,
        Sum.inl.injEq] at this
      rw [this]
      exact ins_at i o r
  · rintro ⟨⟨h1, h2⟩, h3⟩
    funext j
    by_cases hj : j ∈ C
    · simp only [Game.omegaOf, hj, ↓reduceIte, oOf, glue_of_mem C _ _ hj, h1]
    · simp only [Game.omegaOf, hj, ↓reduceIte, oOf, glue_of_not_mem C _ _ hj, Sum.inl.injEq]
      by_cases hji : j = i.1
      · rw [show (⟨j, hj⟩ : COut C) = i from Subtype.ext hji, ins_at, ← h3, hji]
      · have hne : (⟨j, hj⟩ : COut C) ≠ i := fun e => hji (congrArg Subtype.val e)
        exact ((ins_ne i o r ⟨⟨j, hj⟩, hne⟩).trans (h2 _)).symm

variable (G α x₀ y₀) in
/-- The weight of `R_{-i} = r` and `(X, Y) = (xs, ys)` with `W_C` (unnormalised). -/
noncomputable def psiW (i : COut C) (r : RR C X Y A B i) (xs : Fin n → X) (ys : Fin n → Y) :
    ℝ :=
  ∑ a, ∑ b, ∑ ω, if (rIn C a, rIn C b) = r.2.2 ∧ r.1 = (fun c => (xs c.1, ys c.1)) ∧
      (∀ j : {j : COut C // j ≠ i}, r.2.1 j = ω j.1.1) then
    G.bigP α x₀ y₀ St.corr ω xs ys a b * winC C G xs ys a b else 0

theorem qx_restrict (t : CIn C → X × Y) (u : COut C → X × Y) :
    (fun c : CIn C => (qx C t u c.1, qy C t u c.1)) = t :=
  funext fun c => by simp only [qx, qy, glue_of_mem C t u c.2]

/-- `∑_{ω_i} P_{Ω_i Q_i R_{-i} | W_C} = ∑_{a_i, b_i} P_{X_i Y_i R_{-i} A_i B_i | W_C}`. -/
theorem sum_lawOQR_eq (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (i : COut C) (x : X) (y : Y) (r : RR C X Y A B i) :
    ∑ o, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      ∑ ai, ∑ bi, lawFull G α x₀ y₀ C St i ((x, y), r, (ai, bi)) := by
  have hL : ∑ o, (realSetup C hG hα0 hα1 St.corr_isProb).lawOQR i ((o, (x, y)), r) =
      (∑ u : COut C → X × Y, if u i = (x, y) then
        psiW G α x₀ y₀ St i r (qx C r.1 u) (qy C r.1 u) else 0) /
        probWC C G α x₀ y₀ St.corr := by
    simp only [lawOQR, HolSetup.QTVU, marginal, Q_eq]
    rw [pW_eq_probWC C hG hα0 hα1 St.corr_isProb]
    simp only [← Finset.sum_div]
    congr 1
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · have h1 : ∀ o, (ins i o r).1.1 = r.1 := fun o => rfl
      have h2 : ∀ o, (ins i o r).2 = r.2.2 := fun o => rfl
      simp only [Fz_eq_lawFull C hG hα0 hα1 St.corr_isProb, Game.lawFull, h1, h2]
      rw [psiW, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hp : ∀ o, (if (rIn C a, rIn C b) = r.2.2 then
          (∑ ω, if Game.omegaOf C ω (qx C r.1 u) (qy C r.1 u) = oOf C r.1 (ins i o r).1.2 then
            G.bigP α x₀ y₀ St.corr ω (qx C r.1 u) (qy C r.1 u) a b else 0) *
            winC C G (qx C r.1 u) (qy C r.1 u) a b else 0) =
          ∑ ω, if ω i.1 = o then (if (rIn C a, rIn C b) = r.2.2 ∧
            r.1 = (fun c => (qx C r.1 u c.1, qy C r.1 u c.1)) ∧
            (∀ j : {j : COut C // j ≠ i}, r.2.1 j = ω j.1.1) then
            G.bigP α x₀ y₀ St.corr ω (qx C r.1 u) (qy C r.1 u) a b *
              winC C G (qx C r.1 u) (qy C r.1 u) a b else 0) else 0 := by
        intro o
        split_ifs with hv
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [omegaOf_eq_oOf_iff]
          by_cases hT : r.1 = (fun c => (qx C r.1 u c.1, qy C r.1 u c.1)) ∧
              ∀ j : {j : COut C // j ≠ i}, r.2.1 j = ω j.1.1
          · by_cases ho : ω i.1 = o
            · rw [if_pos ⟨hT, ho⟩, if_pos ho, if_pos ⟨hv, hT⟩]
            · rw [if_neg (fun h => ho h.2), if_neg ho, zero_mul]
          · rw [if_neg (fun h => hT h.1), zero_mul]
            split_ifs with h3 h4
            · exact absurd h4.2 hT
            · rfl
            · rfl
        · symm
          refine Finset.sum_eq_zero fun ω _ => ?_
          split_ifs with h3 h4
          · exact absurd h4.1 hv
          · rfl
          · rfl
      simp only [hp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
    · simp
  have hR : ∑ ai, ∑ bi, lawFull G α x₀ y₀ C St i ((x, y), r, (ai, bi)) =
      (∑ xs, ∑ ys, if xs i.1 = x ∧ ys i.1 = y then psiW G α x₀ y₀ St i r xs ys else 0) /
        probWC C G α x₀ y₀ St.corr := by
    simp only [lawFull, ← Finset.sum_div]
    congr 1
    have h1 : ∀ ai : A, (∑ bi : B, ∑ ω : Fin n → X ⊕ Y, ∑ xs : Fin n → X, ∑ ys : Fin n → Y,
        ∑ as : Fin n → A, ∑ bs : Fin n → B,
        if xs i.1 = x ∧ ys i.1 = y ∧ as i.1 = ai ∧ bs i.1 = bi ∧
          r.1 = (fun c => (xs c.1, ys c.1)) ∧ (∀ j, r.2.1 j = ω j.1.1) ∧
          r.2.2 = (rIn C as, rIn C bs) then
        G.bigP α x₀ y₀ St.corr ω xs ys as bs * winC C G xs ys as bs else 0) =
        ∑ ω : Fin n → X ⊕ Y, ∑ xs : Fin n → X, ∑ ys : Fin n → Y, ∑ as : Fin n → A,
          ∑ bs : Fin n → B, ∑ bi : B,
        if xs i.1 = x ∧ ys i.1 = y ∧ as i.1 = ai ∧ bs i.1 = bi ∧
          r.1 = (fun c => (xs c.1, ys c.1)) ∧ (∀ j, r.2.1 j = ω j.1.1) ∧
          r.2.2 = (rIn C as, rIn C bs) then
        G.bigP α x₀ y₀ St.corr ω xs ys as bs * winC C G xs ys as bs else 0 := fun ai =>
      l51_sum_swap5 _
    dsimp only
    rw [Finset.sum_congr rfl fun ai _ => h1 ai, l51_sum_swap5, l51_sum_swap4]
    refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun ys _ => ?_
    have hc : ∀ (as : Fin n → A) (bs : Fin n → B) ω, (∑ ai, ∑ bi,
        if xs i.1 = x ∧ ys i.1 = y ∧ as i.1 = ai ∧ bs i.1 = bi ∧
          r.1 = (fun c => (xs c.1, ys c.1)) ∧ (∀ j, r.2.1 j = ω j.1.1) ∧
          r.2.2 = (rIn C as, rIn C bs) then
        G.bigP α x₀ y₀ St.corr ω xs ys as bs * winC C G xs ys as bs else 0) =
        if xs i.1 = x ∧ ys i.1 = y ∧ (r.1 = (fun c => (xs c.1, ys c.1)) ∧
          (∀ j, r.2.1 j = ω j.1.1) ∧ r.2.2 = (rIn C as, rIn C bs)) then
        G.bigP α x₀ y₀ St.corr ω xs ys as bs * winC C G xs ys as bs else 0 := fun as bs ω =>
      l51_sum_collapse _ _ _ _ _ _
    simp only [hc]
    rw [psiW]
    by_cases hq : xs i.1 = x ∧ ys i.1 = y
    · rw [if_pos hq]
      refine Finset.sum_congr rfl fun as _ => Finset.sum_congr rfl fun bs _ =>
        Finset.sum_congr rfl fun ω _ => if_congr ?_ rfl rfl
      exact ⟨fun h => ⟨h.2.2.2.2.symm, h.2.2.1, h.2.2.2.1⟩,
        fun h => ⟨hq.1, hq.2, h.2.1, h.2.2, h.1.symm⟩⟩
    · rw [if_neg hq]
      exact Finset.sum_eq_zero fun as _ => Finset.sum_eq_zero fun bs _ =>
        Finset.sum_eq_zero fun ω _ => if_neg fun h => hq ⟨h.1, h.2.1⟩
  rw [hL, hR]
  congr 1
  have hre : ∀ H : (Fin n → X) → (Fin n → Y) → ℝ,
      ∑ xs, ∑ ys, H xs ys = ∑ t, ∑ u, H (qx C t u) (qy C t u) := fun H => by
    rw [sum_xy, sum_glue C]; rfl
  rw [hre, Finset.sum_eq_single r.1]
  · refine Finset.sum_congr rfl fun u _ => ?_
    have hxi : qx C r.1 u i.1 = (u i).1 := by simp only [qx, glue_of_not_mem C _ _ i.2]
    have hyi : qy C r.1 u i.1 = (u i).2 := by simp only [qy, glue_of_not_mem C _ _ i.2]
    rw [hxi, hyi]
    exact if_congr Prod.ext_iff rfl rfl
  · intro t _ ht
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [psiW, qx_restrict]
    split_ifs
    · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun ω _ => if_neg fun h => ht h.2.1.symm
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end Law

end L51

end BVY4

end MIPStar
