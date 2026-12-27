import LeanMipstar.ParRep.Section4Statements
import LeanMipstar.Game.Schmidt
import LeanMipstar.QInfo.TraceNorm

/-!
# BVY line 1585: "assume without loss of generality that `ψ` is symmetric"

`symReduction : BVY4.SymReduction`. For a strategy on `ℂ^ι ⊗ ℂ^ι` with coefficient matrix `M`
(`M a b = ψ(a, b)`), the polar decomposition `Mᴴ = U |Mᴴ|` and the spectral decomposition
`|Mᴴ| = W D Wᴴ` (`D = diag(√λ)`, `λ` the eigenvalues of `M Mᴴ`) give `M (U W Wᵀ) = W D Wᵀ`, which
is the form `eq:psi-sym` (line 535) with `v_j = W e_j`. The unitary `T = (U W Wᵀ)ᵀ` is applied to
the second player's side, `ψ' = (1 ⊗ T) ψ`, and Bob's POVM elements become `T E Tᴴ`, so the
correlation is unchanged.
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

namespace MIPStar

namespace BVY4

namespace L52

/-- BVY line 1585 (`eq:psi-sym`, line 535): every strategy on `ℂ^ι ⊗ ℂ^ι` has the same
correlation as one, on the same space, whose state has the symmetric form `IsSymState`. -/
theorem symReduction : BVY4.SymReduction := by
  intro X Y A B _ _ ι _ _ S
  classical
  set M : Matrix ι ι ℂ := Matrix.of fun a b => S.ψ (a, b) with hMdef
  obtain ⟨U, hU, hN⟩ := QInfo.exists_unitary_mul_abs Mᴴ
  set h := isHermitian_conjTranspose_mul_self Mᴴ with hh
  set W : Matrix ι ι ℂ := h.eigenvectorUnitary.1 with hWdef
  set D : Matrix ι ι ℂ := diagonal fun j => ((√(h.eigenvalues j) : ℝ) : ℂ) with hD
  have habs : CFC.abs Mᴴ = W * D * Wᴴ := QInfo.abs_eq_spectral Mᴴ
  have hWu : W ∈ unitary (Matrix ι ι ℂ) := h.eigenvectorUnitary.2
  have hW : Wᴴ * W = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hWu
  have hW' : W * Wᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hWu
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hUU' : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU
  have hDD : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]
    congr 1
    funext j
    simp
  have hM : M = W * D * Wᴴ * Uᴴ := by
    have : M = (Mᴴ)ᴴ := (conjTranspose_conjTranspose M).symm
    rw [this, hN, habs]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDD, Matrix.mul_assoc]
  set X : Matrix ι ι ℂ := U * W * Wᵀ with hX
  have hMX : M * X = W * D * Wᵀ := by
    rw [hM, hX]
    calc W * D * Wᴴ * Uᴴ * (U * W * Wᵀ) = W * D * (Wᴴ * (Uᴴ * U) * W) * Wᵀ := by
          simp only [Matrix.mul_assoc]
      _ = W * D * Wᵀ := by rw [hUU, Matrix.mul_one, hW, Matrix.mul_one]
  have hWT : Wᵀᴴ * Wᵀ = 1 := by
    change Wᴴᵀ * Wᵀ = 1
    rw [← transpose_mul, hW', transpose_one]
  have hWT' : Wᵀ * Wᵀᴴ = 1 := by
    change Wᵀ * Wᴴᵀ = 1
    rw [← transpose_mul, hW, transpose_one]
  have hXX : Xᴴ * X = 1 := by
    rw [hX]
    simp only [conjTranspose_mul]
    calc Wᵀᴴ * (Wᴴ * Uᴴ) * (U * W * Wᵀ) = Wᵀᴴ * (Wᴴ * (Uᴴ * U) * W) * Wᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hW, Matrix.mul_one, hWT]
  have hXX' : X * Xᴴ = 1 := by
    rw [hX]
    simp only [conjTranspose_mul]
    calc U * W * Wᵀ * (Wᵀᴴ * (Wᴴ * Uᴴ)) = U * (W * (Wᵀ * Wᵀᴴ) * Wᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWT', Matrix.mul_one, hW', Matrix.mul_one, hUU']
  set T : Matrix ι ι ℂ := Xᵀ with hT
  have hTT : T * Tᴴ = 1 := by
    change Xᵀ * Xᴴᵀ = 1
    rw [← transpose_mul, hXX, transpose_one]
  have hTT' : Tᴴ * T = 1 := by
    change Xᴴᵀ * Xᵀ = 1
    rw [← transpose_mul, hXX', transpose_one]
  have hV : (Tᴴ)ᴴ * Tᴴ = 1 := by rw [conjTranspose_conjTranspose, hTT]
  set ψ' : ι × ι → ℂ := ((1 : Matrix ι ι ℂ) ⊗ₖ T) *ᵥ S.ψ with hψ'
  have hnorm : star ψ' ⬝ᵥ ψ' = 1 := by
    have := star_kron_dotProduct (1 : Matrix ι ι ℂ) T 1 T 1 1 S.ψ S.ψ
    rw [one_kronecker_one, one_mulVec] at this
    rw [this, conjTranspose_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, hTT',
      one_kronecker_one, one_mulVec, S.norm_ψ]
  refine ⟨⟨ψ', hnorm, S.alice, fun y => (S.bob y).compress Tᴴ hV⟩, ?_, ?_⟩
  · funext x y a b
    simp only [QStrategy.corr, POVM.compress]
    rw [hψ', star_kron_dotProduct, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      conjTranspose_conjTranspose]
    congr 4
    calc Tᴴ * (T * (S.bob y).E b * Tᴴ) * T = (Tᴴ * T) * (S.bob y).E b * (Tᴴ * T) := by
          simp only [Matrix.mul_assoc]
      _ = (S.bob y).E b := by rw [hTT', Matrix.one_mul, Matrix.mul_one]
  · refine ⟨fun j a => W a j, h.eigenvalues, fun j k => ?_, fun j => ?_, fun a b => ?_⟩
    · have := congrFun (congrFun hW j) k
      simpa [mul_apply, one_apply] using this
    · exact eigenvalues_conjTranspose_mul_self_nonneg _ j
    · have h1 := congrFun (congrFun (of_kron_mulVec (1 : Matrix ι ι ℂ) T S.ψ) a) b
      have h2 : (1 : Matrix ι ι ℂ) * M * Tᵀ = W * D * Wᵀ := by
        rw [Matrix.one_mul, hT, transpose_transpose, hMX]
      simp only [of_apply] at h1
      change ψ' (a, b) = _
      rw [hψ', h1, ← hMdef, h2]
      rw [mul_apply]
      simp only [hD, mul_diagonal, transpose_apply]
      refine Finset.sum_congr rfl fun j _ => by ring

end L52

end BVY4

end MIPStar
