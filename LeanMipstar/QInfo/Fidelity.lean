import LeanMipstar.QInfo.TraceNorm

/-!
# Fidelity and Uhlmann's theorem

* `fidelity ρ σ = ‖√ρ √σ‖₁` (unsquared, as in BVY line 1046).
* `polarFactor Ψ`: for a rectangular `Ψ` with `ρ = Ψ Ψᴴ`, a contraction `C` with `Ψ = √ρ C` and
  `Ψ Cᴴ = √ρ`.
* `uhlmann`: BVY Theorem `thm:uhlmann` (line 1054).
-/

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false

noncomputable section

namespace MIPStar.QInfo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The fidelity `F(ρ, σ) = ‖√ρ √σ‖₁` (BVY line 1046; unsquared). -/
def fidelity (ρ σ : Matrix n n ℂ) : ℝ := traceNorm (CFC.sqrt ρ * CFC.sqrt σ)

lemma fidelity_nonneg (ρ σ : Matrix n n ℂ) : 0 ≤ fidelity ρ σ := traceNorm_nonneg _

/-- Every real function is continuous on the (finite) spectrum of a matrix. -/
lemma continuousOn_spectrum (f : ℝ → ℝ) (A : Matrix n n ℂ) : ContinuousOn f (spectrum ℝ A) :=
  (Set.toFinite _).continuousOn f

lemma cfc_mul_cfc (f g : ℝ → ℝ) (A : Matrix n n ℂ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A :=
  (cfc_mul f g A (continuousOn_spectrum f A) (continuousOn_spectrum g A)).symm

lemma conjTranspose_cfc (f : ℝ → ℝ) (A : Matrix n n ℂ) : (cfc f A)ᴴ = cfc f A := by
  rw [← star_eq_conjTranspose]; exact (cfc_predicate f A).star_eq

lemma sqrt_eq_cfc' {A : Matrix n n ℂ} (hA : A.PosSemidef) : CFC.sqrt A = cfc Real.sqrt A :=
  by rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc]

lemma conjTranspose_sqrt {A : Matrix n n ℂ} (hA : A.PosSemidef) : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
  rw [sqrt_eq_cfc' hA, conjTranspose_cfc]

/-- A function bounded by `1` in absolute value gives an operator of norm at most `1`. -/
lemma norm_cfc_le_one {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : ‖cfc f A‖ ≤ 1 := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set W := hA.eigenvectorUnitary
  calc ‖(W : Matrix n n ℂ) * diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *
        star (W : Matrix n n ℂ)‖
      ≤ ‖(W : Matrix n n ℂ)‖ * ‖diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)‖ *
          ‖star (W : Matrix n n ℂ)‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * 1 * 1 := by
        gcongr
        · exact norm_le_one_of_mem_unitary W.2
        · rw [l2_opNorm_diagonal]
          refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
          simpa [Complex.norm_real] using hf _
        · exact norm_le_one_of_mem_unitary (Unitary.star_mem W.2)
    _ = 1 := by norm_num

lemma real_mul_inv_sqrt (x : ℝ) : x * (√x)⁻¹ = √x := by
  rcases le_or_gt x 0 with h | h
  · simp [Real.sqrt_eq_zero'.2 h]
  · have hs : 0 < √x := Real.sqrt_pos.2 h
    field_simp
    rw [Real.sq_sqrt h.le]

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The contraction `C = ρ^{-1/2} Ψ` (pseudo-inverse on the support) for `ρ = Ψ Ψᴴ`. -/
def polarFactor (Ψ : Matrix ιA ιB ℂ) : Matrix ιA ιB ℂ :=
  cfc (fun x => (√x)⁻¹) (Ψ * Ψᴴ) * Ψ

lemma posSemidef_mul_conjTranspose (Ψ : Matrix ιA ιB ℂ) : (Ψ * Ψᴴ).PosSemidef :=
  posSemidef_self_mul_conjTranspose Ψ

/-- `Ψ Cᴴ = √(Ψ Ψᴴ)`. -/
lemma mul_polarFactor_conjTranspose (Ψ : Matrix ιA ιB ℂ) :
    Ψ * (polarFactor Ψ)ᴴ = CFC.sqrt (Ψ * Ψᴴ) := by
  have hsa : IsSelfAdjoint (Ψ * Ψᴴ) := (posSemidef_mul_conjTranspose Ψ).1
  rw [polarFactor, conjTranspose_mul, conjTranspose_cfc, ← Matrix.mul_assoc,
    sqrt_eq_cfc' (posSemidef_mul_conjTranspose Ψ)]
  conv_lhs => arg 1; rw [← cfc_id ℝ (Ψ * Ψᴴ) hsa]
  rw [cfc_mul_cfc]
  congr 1; funext x; exact real_mul_inv_sqrt x

/-- `√(Ψ Ψᴴ) C = Ψ`. -/
lemma sqrt_mul_polarFactor (Ψ : Matrix ιA ιB ℂ) : CFC.sqrt (Ψ * Ψᴴ) * polarFactor Ψ = Ψ := by
  set ρ := Ψ * Ψᴴ
  have hρ : ρ.PosSemidef := posSemidef_mul_conjTranspose Ψ
  have hsa : IsSelfAdjoint ρ := hρ.1
  set P := cfc (fun x => √x * (√x)⁻¹) ρ
  have hP : CFC.sqrt ρ * polarFactor Ψ = P * Ψ := by
    rw [polarFactor, ← Matrix.mul_assoc, sqrt_eq_cfc' hρ, cfc_mul_cfc]
  have hPρ : P * ρ = ρ := by
    conv_lhs => arg 2; rw [← cfc_id ℝ ρ hsa]
    rw [cfc_mul_cfc]
    conv_rhs => rw [← cfc_id ℝ ρ hsa]
    refine cfc_congr fun x hx => ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hρ.nonneg hx
    rcases hx0.lt_or_eq with h | h
    · have : √x ≠ 0 := (Real.sqrt_pos.2 h).ne'
      simp [this]
    · simp [← h]
  have hPh : Pᴴ = P := conjTranspose_cfc _ _
  have hρP : ρ * P = ρ := by
    have := congrArg conjTranspose hPρ
    rwa [conjTranspose_mul, hPh, hρ.1.eq] at this
  rw [hP]
  have hX : (Ψ - P * Ψ) * (Ψ - P * Ψ)ᴴ = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, hPh, Matrix.sub_mul, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc]
    rw [show P * Ψ * Ψᴴ = P * ρ by rw [Matrix.mul_assoc], hPρ, show Ψ * Ψᴴ = ρ from rfl,
      hρP]
    abel
  rw [self_mul_conjTranspose_eq_zero, sub_eq_zero] at hX
  exact hX.symm

/-- The polar factor is a contraction. -/
lemma norm_polarFactor_le (Ψ : Matrix ιA ιB ℂ) : ‖polarFactor Ψ‖ ≤ 1 := by
  set ρ := Ψ * Ψᴴ
  have hρ : ρ.PosSemidef := posSemidef_mul_conjTranspose Ψ
  have hsa : IsSelfAdjoint ρ := hρ.1
  have hCC : polarFactor Ψ * (polarFactor Ψ)ᴴ
      = cfc (fun x => (√x)⁻¹ * x * (√x)⁻¹) ρ := by
    rw [polarFactor, conjTranspose_mul, conjTranspose_cfc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Ψ, show Ψ * Ψᴴ = ρ from rfl]
    conv_lhs => arg 2; arg 1; rw [← cfc_id ℝ ρ hsa]
    rw [cfc_mul_cfc, cfc_mul_cfc]
    congr 1; funext x; simp only [id]; ring
  have h1 : ‖polarFactor Ψ * (polarFactor Ψ)ᴴ‖ ≤ 1 := by
    rw [hCC]
    refine norm_cfc_le_one hρ.1 fun x => ?_
    rcases le_or_gt x 0 with h | h
    · simp [Real.sqrt_eq_zero'.2 h]
    · have hs : 0 < √x := Real.sqrt_pos.2 h
      rw [show (√x)⁻¹ * x * (√x)⁻¹ = 1 by field_simp; rw [Real.sq_sqrt h.le]]
      simp
  have h2 := l2_opNorm_conjTranspose_mul_self (polarFactor Ψ)ᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h2
  rw [h2] at h1
  nlinarith [norm_nonneg (polarFactor Ψ)]

lemma transpose_mem_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    Uᵀ ∈ unitary (Matrix n n ℂ) := by
  have e : ∀ X : Matrix n n ℂ, star Xᵀ = (star X)ᵀ := fun X => rfl
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [e, ← transpose_mul, Unitary.mul_star_self_of_mem hU, transpose_one]
  · rw [e, ← transpose_mul, Unitary.star_mul_self_of_mem hU, transpose_one]

/-- `⟨φ| (1 ⊗ V) |ψ⟩ = Tr(Φᴴ Ψ Vᵀ)` in terms of coefficient matrices. -/
lemma dotProduct_kronecker_mulVec (ψ φ : ιA × ιB → ℂ) (V : Matrix ιB ιB ℂ) :
    star φ ⬝ᵥ (((1 : Matrix ιA ιA ℂ) ⊗ₖ V) *ᵥ ψ)
      = ((coeffMatrix φ)ᴴ * coeffMatrix ψ * Vᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, kronecker_apply, one_apply,
    conjTranspose_apply, coeffMatrix, of_apply, transpose_apply, Pi.star_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero]
  calc _ = ∑ a : ιA, ∑ b : ιB, ∑ b' : ιB, star (φ (a, b)) * (V b b' * ψ (a, b')) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
        simp
    _ = _ := ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `‖Φᴴ Ψ‖₁ = F(Ψ Ψᴴ, Φ Φᴴ)`. -/
theorem traceNorm_conjTranspose_mul_eq_fidelity (Ψ Φ : Matrix ιA ιB ℂ) :
    traceNorm (Φᴴ * Ψ) = fidelity (Ψ * Ψᴴ) (Φ * Φᴴ) := by
  set Cψ := polarFactor Ψ
  set Cφ := polarFactor Φ
  set sρ := CFC.sqrt (Ψ * Ψᴴ)
  set sσ := CFC.sqrt (Φ * Φᴴ)
  have hsρ : sρᴴ = sρ := conjTranspose_sqrt (posSemidef_mul_conjTranspose Ψ)
  have hsσ : sσᴴ = sσ := conjTranspose_sqrt (posSemidef_mul_conjTranspose Φ)
  have hΨ : sρ * Cψ = Ψ := sqrt_mul_polarFactor Ψ
  have hΦ : sσ * Cφ = Φ := sqrt_mul_polarFactor Φ
  have hσ' : Φ * Cφᴴ = sσ := mul_polarFactor_conjTranspose Φ
  have hF : fidelity (Ψ * Ψᴴ) (Φ * Φᴴ) = traceNorm (sσ * sρ) := by
    rw [fidelity, ← traceNorm_conjTranspose, conjTranspose_mul, hsρ, hsσ]
  have hCψ := norm_polarFactor_le Ψ
  have hCφ := norm_polarFactor_le Φ
  rw [hF]
  apply le_antisymm
  · obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq (Φᴴ * Ψ)
    have e : (Φᴴ * Ψ * U).trace = (sσ * sρ * (Cψ * U * Cφᴴ)).trace := by
      rw [← hΨ, ← hΦ, conjTranspose_mul, hsσ]
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hb := norm_trace_mul_le (sσ * sρ) (Cψ * U * Cφᴴ)
    rw [← e, h, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)] at hb
    refine hb.trans ?_
    have : ‖Cψ * U * Cφᴴ‖ ≤ 1 := by
      calc ‖Cψ * U * Cφᴴ‖ ≤ ‖Cψ‖ * ‖U‖ * ‖Cφᴴ‖ := by
            refine (l2_opNorm_mul _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ 1 * 1 * 1 := by
            rw [l2_opNorm_conjTranspose]
            gcongr
            exact norm_le_one_of_mem_unitary hU
        _ = 1 := by norm_num
    simpa using mul_le_mul_of_nonneg_left this (traceNorm_nonneg (sσ * sρ))
  · obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq (sσ * sρ)
    have hσ'' : Cφ * Φᴴ = sσ := by
      have := congrArg conjTranspose hσ'
      rwa [conjTranspose_mul, conjTranspose_conjTranspose, hsσ] at this
    have hρ'' : Ψ * Cψᴴ = sρ := mul_polarFactor_conjTranspose Ψ
    have e : (sσ * sρ * U).trace = (Φᴴ * Ψ * (Cψᴴ * U * Cφ)).trace := by
      rw [← hσ'', ← hρ'']
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hb := norm_trace_mul_le (Φᴴ * Ψ) (Cψᴴ * U * Cφ)
    rw [← e, h, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)] at hb
    refine hb.trans ?_
    have : ‖Cψᴴ * U * Cφ‖ ≤ 1 := by
      calc ‖Cψᴴ * U * Cφ‖ ≤ ‖Cψᴴ‖ * ‖U‖ * ‖Cφ‖ := by
            refine (l2_opNorm_mul _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ 1 * 1 * 1 := by
            rw [l2_opNorm_conjTranspose]
            gcongr
            exact norm_le_one_of_mem_unitary hU
        _ = 1 := by norm_num
    simpa using mul_le_mul_of_nonneg_left this (traceNorm_nonneg (Φᴴ * Ψ))

/-- **Uhlmann's theorem** (BVY `thm:uhlmann`, line 1054): for bipartite vectors `ψ`, `φ` with
reduced states `ρ = tr_B |ψ⟩⟨ψ|` and `σ = tr_B |φ⟩⟨φ|`, there is a unitary `V` on `B` with
`⟨φ| (1 ⊗ V) |ψ⟩ = F(ρ, σ)`. -/
theorem uhlmann (ψ φ : ιA × ιB → ℂ) :
    ∃ V ∈ unitary (Matrix ιB ιB ℂ),
      star φ ⬝ᵥ (((1 : Matrix ιA ιA ℂ) ⊗ₖ V) *ᵥ ψ)
        = (fidelity (traceB (pureState ψ)) (traceB (pureState φ)) : ℂ) := by
  obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq ((coeffMatrix φ)ᴴ * coeffMatrix ψ)
  refine ⟨Uᵀ, transpose_mem_unitary hU, ?_⟩
  rw [dotProduct_kronecker_mulVec, transpose_transpose, h, traceB_pureState, traceB_pureState,
    traceNorm_conjTranspose_mul_eq_fidelity]

end MIPStar.QInfo

end
