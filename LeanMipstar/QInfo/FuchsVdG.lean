import LeanMipstar.QInfo.Fidelity
import LeanMipstar.QInfo.PureDist
import LeanMipstar.QInfo.Helstrom

/-!
# The Fuchs–van de Graaf inequalities

BVY eq. `fuchs-graaf` (line 1049): for density matrices `ρ`, `σ`,
`1 - F(ρ, σ) ≤ ½ ‖ρ - σ‖₁ ≤ √(1 - F(ρ, σ)²)`.

* Upper bound: via the purifications `ψ(i, j) = √ρ i j`, Uhlmann's theorem, monotonicity of the
  trace norm under the partial trace and the pure-state formula.
* Lower bound: via the Powers–Størmer inequality `Tr (A - B)² ≤ ‖A² - B²‖₁` for `A, B ⪰ 0`.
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

/-! ### Purifications -/

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The coefficient matrix of `(1 ⊗ V) ψ` is `Ψ Vᵀ`. -/
lemma coeffMatrix_kronecker_mulVec (ψ : ιA × ιB → ℂ) (V : Matrix ιB ιB ℂ) :
    coeffMatrix (((1 : Matrix ιA ιA ℂ) ⊗ₖ V) *ᵥ ψ) = coeffMatrix ψ * Vᵀ := by
  ext a b
  simp only [coeffMatrix, of_apply, mulVec, dotProduct, mul_apply, transpose_apply,
    kronecker_apply, one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp only [if_true]
  exact Finset.sum_congr rfl fun b' _ => mul_comm _ _

/-- The canonical purification `ψ(i, j) = (√ρ) i j` of `ρ`. -/
def purification (ρ : Matrix n n ℂ) : n × n → ℂ := fun p => CFC.sqrt ρ p.1 p.2

lemma coeffMatrix_purification (ρ : Matrix n n ℂ) : coeffMatrix (purification ρ) = CFC.sqrt ρ := by
  ext i j; rfl

/-- `ψ_ρ` purifies `ρ`: `tr_B |ψ_ρ⟩⟨ψ_ρ| = ρ`. -/
theorem traceB_pureState_purification {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    traceB (pureState (purification ρ)) = ρ := by
  rw [traceB_pureState, coeffMatrix_purification, conjTranspose_sqrt hρ,
    CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

/-- A purification of a density matrix is a unit vector. -/
lemma norm_purification {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    star (purification ρ) ⬝ᵥ purification ρ = 1 := by
  rw [← trace_pureState, ← trace_traceB, traceB_pureState_purification hρ.posSemidef, hρ.trace_eq]

/-! ### Upper bound -/

/-- **Fuchs–van de Graaf, upper bound**: `½ ‖ρ - σ‖₁ ≤ √(1 - F(ρ, σ)²)`. -/
theorem traceDist_le_sqrt_one_sub_fidelity_sq {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : traceNorm (ρ - σ) / 2 ≤ √(1 - fidelity ρ σ ^ 2) := by
  set ψ := purification ρ
  set φ := purification σ
  obtain ⟨V, hV, h⟩ := uhlmann ψ φ
  rw [traceB_pureState_purification hρ.posSemidef,
    traceB_pureState_purification hσ.posSemidef] at h
  set χ := ((1 : Matrix n n ℂ) ⊗ₖ V) *ᵥ ψ
  have hχρ : traceB (pureState χ) = ρ := by
    rw [traceB_pureState, coeffMatrix_kronecker_mulVec, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ, ← star_eq_conjTranspose (Vᵀ),
      Unitary.mul_star_self_of_mem (transpose_mem_unitary hV), Matrix.one_mul,
      ← traceB_pureState, traceB_pureState_purification hρ.posSemidef]
  have hχ : star χ ⬝ᵥ χ = 1 := by
    rw [← trace_pureState, ← trace_traceB, hχρ, hρ.trace_eq]
  have hφ : star φ ⬝ᵥ φ = 1 := norm_purification hσ
  have hdist := traceNorm_pureState_sub hχ hφ
  have hc : ‖star χ ⬝ᵥ φ‖ = fidelity ρ σ := by
    rw [star_dotProduct_swap, norm_star, h, Complex.norm_real,
      Real.norm_of_nonneg (fidelity_nonneg _ _)]
  rw [hc] at hdist
  have hmono := traceNorm_traceB_le (pureState χ - pureState φ)
  rw [traceB_sub, hχρ, traceB_pureState_purification hσ.posSemidef, hdist] at hmono
  linarith

/-! ### Lower bound -/

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] in
/-- **Powers–Størmer inequality**: for `A, B ⪰ 0`, `Re Tr (A - B)² ≤ ‖A² - B²‖₁`. -/
theorem powers_stormer {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A - B) * (A - B)).trace.re ≤ traceNorm (A * A - B * B) := by
  set X := A - B
  have hX : X.IsHermitian := hA.1.sub hB.1
  have hsa : IsSelfAdjoint X := hX
  set S := cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) X
  have hSX : S * X = CFC.abs X := by
    rw [CFC.abs_eq_cfc_norm X hsa]
    conv_lhs => arg 2; rw [← cfc_id ℝ X hsa]
    rw [cfc_mul_cfc]
    congr 1; funext x
    simp only [id, Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hXS : X * S = CFC.abs X := by
    rw [← hSX]
    conv_lhs => arg 1; rw [← cfc_id ℝ X hsa]
    conv_rhs => arg 2; rw [← cfc_id ℝ X hsa]
    rw [cfc_mul_cfc, cfc_mul_cfc]
    congr 1; funext x; ring
  have hS : ‖S‖ ≤ 1 := norm_cfc_le_one hX fun x => by split_ifs <;> norm_num
  have hP : (CFC.abs X - X).PosSemidef := by
    rw [CFC.abs_sub_self X hsa]
    exact (smul_nonneg (by norm_num) (CFC.negPart_nonneg X)).posSemidef
  have hQ : (CFC.abs X + X).PosSemidef := by
    rw [CFC.abs_add_self X hsa]
    exact (smul_nonneg (by norm_num) (CFC.posPart_nonneg X)).posSemidef
  set M := A * A - B * B
  have e : (2 : ℂ) • M = X * (A + B) + (A + B) * X := by
    simp only [M, X, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, two_smul]
    abel
  have key : (M * S).trace = ((A + B) * CFC.abs X).trace := by
    have h2 : (2 : ℂ) * (M * S).trace = 2 * ((A + B) * CFC.abs X).trace := by
      rw [← smul_eq_mul (2 : ℂ), ← trace_smul, ← Matrix.smul_mul, e,
        Matrix.add_mul, trace_add, Matrix.mul_assoc X,
        trace_mul_comm X, Matrix.mul_assoc, hSX, Matrix.mul_assoc, hXS, two_mul]
    exact mul_left_cancel₀ two_ne_zero h2
  have hlow : ((A - B) * (A - B)).trace.re ≤ ((A + B) * CFC.abs X).trace.re := by
    have e2 : (CFC.abs X - X) * A + (CFC.abs X + X) * B
        = CFC.abs X * (A + B) - X * (A - B) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul]
      abel
    have h1 := PosSemidef.trace_mul_nonneg hP hA
    have h2 := PosSemidef.trace_mul_nonneg hQ hB
    have h3 : (0 : ℂ) ≤ (CFC.abs X * (A + B)).trace - (X * (A - B)).trace := by
      rw [← trace_sub, ← e2, trace_add]; exact add_nonneg h1 h2
    have := (Complex.nonneg_iff.1 h3).1
    rw [Complex.sub_re, trace_mul_comm (CFC.abs X)] at this
    change 0 ≤ ((A + B) * CFC.abs X).trace.re - (X * X).trace.re at this
    linarith
  have hupp : (M * S).trace.re ≤ traceNorm M := by
    refine (Complex.re_le_norm _).trans ((norm_trace_mul_le M S).trans ?_)
    simpa using mul_le_mul_of_nonneg_left hS (traceNorm_nonneg M)
  rw [key] at hupp
  linarith

/-- **Fuchs–van de Graaf, lower bound**: `1 - F(ρ, σ) ≤ ½ ‖ρ - σ‖₁`. -/
theorem one_sub_fidelity_le_traceDist {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : 1 - fidelity ρ σ ≤ traceNorm (ρ - σ) / 2 := by
  set A := CFC.sqrt ρ
  set B := CFC.sqrt σ
  have hA : A.PosSemidef := (CFC.sqrt_nonneg ρ).posSemidef
  have hB : B.PosSemidef := (CFC.sqrt_nonneg σ).posSemidef
  have hAA : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hBB : B * B = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hps := powers_stormer hA hB
  rw [hAA, hBB] at hps
  have htr : ((A - B) * (A - B)).trace = 2 - 2 * (A * B).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, hAA, hBB, hρ.trace_eq, hσ.trace_eq]
    rw [trace_mul_comm B A]
    ring
  rw [htr] at hps
  have hre : (A * B).trace.re ≤ fidelity ρ σ := by
    have h := norm_trace_mul_le (A * B) 1
    rw [Matrix.mul_one] at h
    refine (Complex.re_le_norm _).trans (h.trans ?_)
    simpa [fidelity] using mul_le_mul_of_nonneg_left (norm_le_one_of_mem_unitary (one_mem _))
      (traceNorm_nonneg (A * B))
  simp only [Complex.sub_re, Complex.mul_re] at hps
  norm_num at hps
  linarith

/-- **Fuchs–van de Graaf inequalities** (BVY eq. `fuchs-graaf`, line 1049):
`1 - F(ρ, σ) ≤ ½ ‖ρ - σ‖₁ ≤ √(1 - F(ρ, σ)²)` for density matrices `ρ`, `σ`. -/
theorem fuchs_van_de_graaf {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    1 - fidelity ρ σ ≤ traceNorm (ρ - σ) / 2 ∧
      traceNorm (ρ - σ) / 2 ≤ √(1 - fidelity ρ σ ^ 2) :=
  ⟨one_sub_fidelity_le_traceDist hρ hσ, traceDist_le_sqrt_one_sub_fidelity_sq hρ hσ⟩

end MIPStar.QInfo

end
