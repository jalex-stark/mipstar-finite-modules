import LeanMipstar.ParRep.L42States

/-!
# Purifications of `ξ^{E_A}` and `λ^{E_B}` (BVY `clm:xi-purification`, `clm:lambda-purification`)

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), lines 1263–1314.

* `condRedA_eq`, `condRedB_eq`: the explicit conditioned states of `L42States` are the reduced
  states of the normalised vectors `Φ̃ = phiTilde` (the computation `eq:xi-purification-1`, with
  the trace normalisation in place of `gamma-def-3`).
* `xi_purification`, `xi_purification_bot`: `clm:xi-purification` (both parts).
* `lambda_purification`, `lambda_purification_bot`: `clm:lambda-purification`.

No hypothesis on `r` (such as `r ∈ W_C`) is needed: at zero-probability events both sides are `0`.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42

open SkewReal BVYStates GammaReal QInfo

section Generic

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The coefficient matrix of `(M ⊗ N) ψ` is `M Ψ Nᵀ`. -/
theorem coeffMatrix_kron_mulVec (M : Matrix ιA ιA ℂ) (N : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    coeffMatrix ((M ⊗ₖ N) *ᵥ ψ) = M * coeffMatrix ψ * Nᵀ := by
  ext i j
  simp only [coeffMatrix, of_apply, mulVec, dotProduct, kroneckerMap_apply, mul_apply,
    transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `tr_B (√S ⊗ √T)[ψ] = √S Ψ Tᵀ Ψᴴ √S`: linear in `T` (the computation of line 1283). -/
theorem traceB_pure_phiState (S : Matrix ιA ιA ℂ) {T : Matrix ιB ιB ℂ}
    (hT : T.PosSemidef) (ψ : ιA × ιB → ℂ) :
    traceB (pureState (phiState S T ψ)) =
      CFC.sqrt S * coeffMatrix ψ * Tᵀ * (coeffMatrix ψ)ᴴ * CFC.sqrt S := by
  have h1 : (CFC.sqrt S)ᴴ = CFC.sqrt S := (CFC.sqrt_nonneg S).posSemidef.1
  have h2 : (CFC.sqrt T)ᴴ = CFC.sqrt T := (CFC.sqrt_nonneg T).posSemidef.1
  have h3 : (CFC.sqrt T)ᵀ * ((CFC.sqrt T)ᵀ)ᴴ = Tᵀ := by
    rw [transpose_conjTranspose, ← conjTranspose_transpose, h2, ← transpose_mul,
      CFC.sqrt_mul_sqrt_self T hT.nonneg]
  rw [traceB_pureState, phiState, coeffMatrix_kron_mulVec, conjTranspose_mul,
    conjTranspose_mul, h1, ← h3]
  simp only [Matrix.mul_assoc]

/-- `tr_A (√S ⊗ √T)[ψ] = √T Ψᵀ Sᵀ (Ψᵀ)ᴴ √T`: linear in `S`. -/
theorem traceA_pure_phiState {S : Matrix ιA ιA ℂ} (T : Matrix ιB ιB ℂ) (hS : S.PosSemidef)
    (ψ : ιA × ιB → ℂ) :
    traceA (pureState (phiState S T ψ)) =
      CFC.sqrt T * (coeffMatrix ψ)ᵀ * Sᵀ * ((coeffMatrix ψ)ᵀ)ᴴ * CFC.sqrt T := by
  have h1 : (CFC.sqrt S)ᴴ = CFC.sqrt S := (CFC.sqrt_nonneg S).posSemidef.1
  have h2 : (CFC.sqrt T)ᴴ = CFC.sqrt T := (CFC.sqrt_nonneg T).posSemidef.1
  have h3 : (CFC.sqrt S)ᵀ * ((CFC.sqrt S)ᵀ)ᴴ = Sᵀ := by
    rw [transpose_conjTranspose, ← conjTranspose_transpose, h1, ← transpose_mul,
      CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [traceA_pureState, phiState, coeffMatrix_kron_mulVec, transpose_mul, transpose_mul,
    transpose_transpose, conjTranspose_mul, conjTranspose_mul, h2, ← h3]
  simp only [Matrix.mul_assoc]

/-- `|cv⟩⟨cv| = c² |v⟩⟨v|` for real `c`. -/
theorem pureState_smul_real (c : ℝ) (v : ιA × ιB → ℂ) :
    pureState ((c : ℂ) • v) = ((c ^ 2 : ℝ) : ℂ) • pureState v := by
  ext i j
  simp only [pureState_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- Linearity of `⟨ψ| S ⊗ · |ψ⟩` in the Bob operator. -/
theorem expect_kron_avgOp {Υ : Type*} [Fintype Υ] (ψ : ιA × ιB → ℂ) (S : Matrix ιA ιA ℂ)
    (q : Υ → ℝ) (F : Υ → Matrix ιB ιB ℂ) :
    expect ψ (S ⊗ₖ avgOp q F) = ∑ υ, q υ * expect ψ (S ⊗ₖ F υ) := by
  simp only [expect, avgOp, kron_sum, Matrix.kronecker_smul, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, Complex.re_sum, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- Linearity of `⟨ψ| · ⊗ T |ψ⟩` in the Alice operator. -/
theorem expect_avgOp_kron {Ξ : Type*} [Fintype Ξ] (ψ : ιA × ιB → ℂ) (T : Matrix ιB ιB ℂ)
    (p : Ξ → ℝ) (F : Ξ → Matrix ιA ιA ℂ) :
    expect ψ (avgOp p F ⊗ₖ T) = ∑ ξ, p ξ * expect ψ (F ξ ⊗ₖ T) := by
  simp only [expect, avgOp, sum_kron, Matrix.smul_kronecker, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, Complex.re_sum, smul_eq_mul,
    Complex.re_ofReal_mul]


/-- `tr_B |Φ̃⟩⟨Φ̃| = γ⁻² tr_B |Φ⟩⟨Φ|` with `γ² = ⟨ψ|S ⊗ T|ψ⟩` (`eq:def-psitt`). -/
theorem traceB_pure_phiTilde {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) (ψ : ιA × ιB → ℂ) :
    traceB (pureState (phiTilde S T ψ)) =
      (((expect ψ (S ⊗ₖ T))⁻¹ : ℝ) : ℂ) • traceB (pureState (phiState S T ψ)) := by
  rw [phiTilde, ← Complex.ofReal_inv, pureState_smul_real, traceB_smul, inv_pow,
    gammaN_sq hS hT]

/-- `tr_A |Φ̃⟩⟨Φ̃| = γ⁻² tr_A |Φ⟩⟨Φ|`. -/
theorem traceA_pure_phiTilde {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) (ψ : ιA × ιB → ℂ) :
    traceA (pureState (phiTilde S T ψ)) =
      (((expect ψ (S ⊗ₖ T))⁻¹ : ℝ) : ℂ) • traceA (pureState (phiState S T ψ)) := by
  rw [phiTilde, ← Complex.ofReal_inv, pureState_smul_real, traceA_smul, inv_pow,
    gammaN_sq hS hT]

/-- Generic form of `clm:xi-purification` (line 1263): the explicit conditioned state
`condRedA S q F ψ` is the reduced state on `E_A` of `Φ̃ = γ⁻¹ (√S ⊗ √(𝔼_q F)) ψ`. -/
theorem condRedA_eq {Υ : Type*} [Fintype Υ] {S : Matrix ιA ιA ℂ} {q : Υ → ℝ}
    {F : Υ → Matrix ιB ιB ℂ} (hS : S.PosSemidef) (hq : ∀ υ, 0 ≤ q υ)
    (hF : ∀ υ, (F υ).PosSemidef) (ψ : ιA × ιB → ℂ) :
    condRedA S q F ψ = traceB (pureState (phiTilde S (avgOp q F) ψ)) := by
  have hA : (avgOp q F).PosSemidef :=
    Matrix.posSemidef_sum _ fun υ _ => (hF υ).smul (by exact_mod_cast hq υ)
  rw [traceB_pure_phiTilde hS hA, expect_kron_avgOp, condRedA, traceB_pure_phiState S hA]
  congr 1
  simp only [traceB_pure_phiState S (hF _), avgOp, transpose_sum, transpose_smul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Generic form of `clm:lambda-purification` (line 1314). -/
theorem condRedB_eq {Ξ : Type*} [Fintype Ξ] {T : Matrix ιB ιB ℂ} {p : Ξ → ℝ}
    {F : Ξ → Matrix ιA ιA ℂ} (hT : T.PosSemidef) (hp : ∀ ξ, 0 ≤ p ξ)
    (hF : ∀ ξ, (F ξ).PosSemidef) (ψ : ιA × ιB → ℂ) :
    condRedB T p F ψ = traceA (pureState (phiTilde (avgOp p F) T ψ)) := by
  have hA : (avgOp p F).PosSemidef :=
    Matrix.posSemidef_sum _ fun ξ _ => (hF ξ).smul (by exact_mod_cast hp ξ)
  rw [traceA_pure_phiTilde hA hT, expect_avgOp_kron, condRedB, traceA_pure_phiState T hA]
  congr 1
  simp only [traceA_pure_phiState T (hF _), avgOp, transpose_sum, transpose_smul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end Generic

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} (x₀ : X) (y₀ : Y) {n : ℕ} {C : Finset (Fin n)}
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `mixOp η P P = P`. -/
theorem mixOp_self_L42 {ι : Type*} (η : ℝ) (P : Matrix ι ι ℂ) : mixOp η P P = P := by
  rw [mixOp, ← add_smul]; push_cast; rw [add_sub_cancel, one_smul]

/-- `A_{ω_{-i}, ⊥/⊥} = A_{ω_{-i}, ⊥}`. -/
theorem opAbx_anchor_L42 {i : COut C} (r : RR C X Y A B i) :
    opAbx G α x₀ C St r x₀ = opA G α x₀ C St r x₀ := mixOp_self_L42 _ _

/-- `B_{ω_{-i}, ⊥/⊥} = B_{ω_{-i}, ⊥}`. -/
theorem opBby_anchor_L42 {i : COut C} (r : RR C X Y A B i) :
    opBby G α x₀ y₀ C St r y₀ = opB G α x₀ y₀ C St r y₀ := mixOp_self_L42 _ _

/-- `A_{ω_{-i}, x}(a_C)` is positive semidefinite. -/
theorem opA_psd_L42 (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (x : X) :
    (opA G α x₀ C St r x).PosSemidef :=
  avgOp_posSemidef _ (pX_nonneg i.1 _ hα0 hα1 x) _ fun _ =>
    margOp_posSemidef _ _ ((St.alice _).posSemidef) _

/-- `B_{ω_{-i}, y}(b_C)` is positive semidefinite. -/
theorem opB_psd_L42 (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i) (y : Y) :
    (opB G α x₀ y₀ C St r y).PosSemidef :=
  avgOp_posSemidef _ (qY_nonneg i.1 _ hα0 hα1 y) _ fun _ =>
    margOp_posSemidef _ _ ((St.bob _).posSemidef) _

theorem mixOp_psd_L42 {ι : Type*} [Fintype ι] {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) : (mixOp η P Q).PosSemidef :=
  (hP.smul (by exact_mod_cast h0)).add (hQ.smul (by exact_mod_cast sub_nonneg.2 h1))

theorem eta_mem_L42 (hα0 : 0 < α) (hα1 : α < 1) : 0 ≤ Game.eta α ∧ Game.eta α ≤ 1 := by
  constructor <;> (rw [Game.eta]; linarith)

/-- BVY `clm:xi-purification` (line 1263), first part: `Φ̃_{r_{-i},⊥/x,y}` purifies
`ξ^{E_A}_{r_{-i},x,y}`. -/
theorem xi_purification (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (x : X) (y : Y) :
    xiEA G α x₀ y₀ C St r (.inl x) y = traceB (pureState (phiTbx G α x₀ y₀ C St r x y)) := by
  have hS := mixOp_psd_L42 (eta_mem_L42 hα0 hα1).1 (eta_mem_L42 hα0 hα1).2
    (opA_psd_L42 (G := G) x₀ St hα0 hα1 r x₀) (opA_psd_L42 (G := G) x₀ St hα0 hα1 r x)
  exact condRedA_eq hS (qY_nonneg i.1 _ hα0 hα1 y)
    (fun _ => margOp_posSemidef _ _ ((St.bob _).posSemidef) _) St.ψ

/-- BVY `clm:xi-purification`, "Furthermore" part: `Φ̃_{r_{-i},⊥,y}` purifies
`ξ^{E_A}_{r_{-i},⊥,y}`. -/
theorem xi_purification_bot (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (y : Y) :
    xiEA G α x₀ y₀ C St r (.inl x₀) y = traceB (pureState (phiT G α x₀ y₀ C St r x₀ y)) := by
  rw [xi_purification x₀ y₀ St hα0 hα1, phiTbx, opAbx_anchor_L42, phiT]

/-- BVY `clm:lambda-purification` (line 1314), general `y`: `Φ̃_{r_{-i},x,⊥/y}` purifies
`λ^{E_B}_{r_{-i},x,y}`. -/
theorem lambda_purification (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (x : X) (y : Y) :
    lamEB G α x₀ y₀ C St r (.inr y) x =
      traceA (pureState (phiTilde (opA G α x₀ C St r x) (opBby G α x₀ y₀ C St r y) St.ψ)) := by
  have hT := mixOp_psd_L42 (eta_mem_L42 hα0 hα1).1 (eta_mem_L42 hα0 hα1).2
    (opB_psd_L42 (G := G) x₀ y₀ St hα0 hα1 r y₀)
    (opB_psd_L42 (G := G) x₀ y₀ St hα0 hα1 r y)
  exact condRedB_eq hT (pX_nonneg i.1 _ hα0 hα1 x)
    (fun _ => margOp_posSemidef _ _ ((St.alice _).posSemidef) _) St.ψ

/-- BVY `clm:lambda-purification` (line 1314): `Φ̃_{r_{-i},x,⊥}` purifies
`λ^{E_B}_{r_{-i},x,⊥}`. -/
theorem lambda_purification_bot (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (x : X) :
    lamEB G α x₀ y₀ C St r (.inr y₀) x = traceA (pureState (phiT G α x₀ y₀ C St r x y₀)) := by
  rw [lambda_purification x₀ y₀ St hα0 hα1, opBby_anchor_L42, phiT]

end MIPStar.BVY4.L42
