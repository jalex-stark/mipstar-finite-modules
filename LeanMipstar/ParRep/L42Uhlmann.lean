import LeanMipstar.ParRep.Section4Basic
import LeanMipstar.QInfo.FuchsVdG

/-!
# From close reduced states to close vectors (BVY, proof of `lem:unitary_bounds`, line 1290)

The last step of the proof of `lem:unitary_bounds` (lines 1290–1306): two purifications whose
reduced states are close in trace norm are close as vectors after a unitary on the purifying
register. By Uhlmann's theorem (`QInfo.uhlmann`, `thm:uhlmann`) there is a unitary `V` with
`⟨φ, (I ⊗ V) ψ⟩ = F(ρ_ψ, ρ_φ)`, so `‖(I ⊗ V) ψ - φ‖² = 2 - 2F ≤ ‖ρ_ψ - ρ_φ‖₁` by
Fuchs–van de Graaf (`QInfo.fuchs_van_de_graaf`, `eq:fuchs-graaf`).

The vectors `Φ̃` of the paper are unit vectors or (where `γ = 0`, a case the paper does not
consider) zero; the bound holds in both cases (`exists_unitary_B`, `exists_unitary_A`).
-/

open Matrix
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.BVY4.L42

open QInfo

section Vec

variable {ι : Type*} [Fintype ι]

/-- `⟨v, v⟩ = ‖v‖²` as a complex number. -/
theorem dot_self_eq_vnorm_sq (v : ι → ℂ) : star v ⬝ᵥ v = ((vnorm v ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, vnorm_sq]
  · rw [Complex.ofReal_im]
    simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_eq_zero fun i _ => by ring

/-- `‖u - v‖² = ‖u‖² + ‖v‖² - 2 Re ⟨v, u⟩`. -/
theorem vnorm_sub_sq (u v : ι → ℂ) :
    vnorm (u - v) ^ 2 = vnorm u ^ 2 + vnorm v ^ 2 - 2 * (star v ⬝ᵥ u).re := by
  have h : (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
    have : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
      rw [Matrix.star_dotProduct]
    rw [this, Complex.star_def, Complex.conj_re]
  rw [vnorm_sq, vnorm_sq, vnorm_sq, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, h]
  ring

end Vec

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The trace norm of the reduced state on `A` of `|ψ⟩⟨ψ|` is `‖ψ‖²`. -/
theorem traceNorm_traceB_pureState (ψ : ιA × ιB → ℂ) :
    traceNorm (traceB (pureState ψ)) = vnorm ψ ^ 2 := by
  have h := traceNorm_of_posSemidef (PosSemidef.traceB (pureState_posSemidef ψ))
  rw [trace_traceB, trace_pureState, dot_self_eq_vnorm_sq] at h
  exact_mod_cast h

theorem traceB_pureState_zero : traceB (pureState (0 : ιA × ιB → ℂ)) = 0 := by
  ext i j; simp [traceB_apply, pureState_apply]

/-- A vector of norm `1` gives a density matrix on `A`. -/
theorem isDensity_traceB_pureState {ψ : ιA × ιB → ℂ} (h : vnorm ψ = 1) :
    IsDensity (traceB (pureState ψ)) :=
  IsDensity.traceB (isDensity_pureState (by rw [dot_self_eq_vnorm_sq, h]; simp))

/-- Uhlmann's theorem (`thm:uhlmann`) with Fuchs–van de Graaf (`eq:fuchs-graaf`), as used at
BVY lines 1290–1306: for `ψ`, `φ` each of norm `0` or `1` there is a unitary `V` on `B` with
`‖(I ⊗ V) ψ - φ‖² ≤ ‖tr_B ψψ† - tr_B φφ†‖₁`. -/
theorem exists_unitary_B (ψ φ : ιA × ιB → ℂ) (hψ : vnorm ψ = 0 ∨ vnorm ψ = 1)
    (hφ : vnorm φ = 0 ∨ vnorm φ = 1) :
    ∃ V : Matrix.unitaryGroup ιB ℂ,
      vnorm (((1 : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) *ᵥ ψ - φ) ^ 2 ≤
        traceNorm (traceB (pureState ψ) - traceB (pureState φ)) := by
  rcases hψ with hψ | hψ
  · refine ⟨1, le_of_eq ?_⟩
    rw [vnorm_eq_zero.mp hψ, mulVec_zero, zero_sub, vnorm_neg, traceB_pureState_zero,
      traceNorm_sub_comm, sub_zero, traceNorm_traceB_pureState]
  rcases hφ with hφ | hφ
  · refine ⟨1, le_of_eq ?_⟩
    rw [vnorm_eq_zero.mp hφ, sub_zero, traceB_pureState_zero, sub_zero,
      traceNorm_traceB_pureState]
    rw [show ((1 : Matrix.unitaryGroup ιB ℂ) : Matrix ιB ιB ℂ) = 1 from rfl, one_kronecker_one,
      one_mulVec]
  obtain ⟨V, hV, hF⟩ := uhlmann ψ φ
  refine ⟨⟨V, hV⟩, ?_⟩
  have hw : vnorm (((1 : Matrix ιA ιA ℂ) ⊗ₖ V) *ᵥ ψ) = 1 := by
    rw [vnorm_unitary (kronecker_mem_unitary (one_mem _) hV), hψ]
  have hfv := (fuchs_van_de_graaf (isDensity_traceB_pureState hψ)
    (isDensity_traceB_pureState hφ)).1
  change vnorm (((1 : Matrix ιA ιA ℂ) ⊗ₖ V) *ᵥ ψ - φ) ^ 2 ≤ _
  rw [vnorm_sub_sq, hw, hφ, hF, Complex.ofReal_re]
  linarith

/-- The swap `ℂ^A ⊗ ℂ^B → ℂ^B ⊗ ℂ^A` on vectors. -/
def swapV (v : ιA × ιB → ℂ) : ιB × ιA → ℂ := fun p => v (p.2, p.1)

omit [DecidableEq ιA] [DecidableEq ιB] in
theorem dot_swapV (u v : ιA × ιB → ℂ) : star (swapV u) ⬝ᵥ swapV v = star u ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, swapV]
  exact (Equiv.prodComm ιB ιA).sum_comp (fun q => star (u q) * v q)

omit [DecidableEq ιA] [DecidableEq ιB] in
theorem vnorm_swapV (v : ιA × ιB → ℂ) : vnorm (swapV v) = vnorm v := by
  rw [vnorm, vnorm, dot_swapV]

theorem one_kron_mulVec_swapV (U : Matrix ιA ιA ℂ) (v : ιA × ιB → ℂ) :
    ((1 : Matrix ιB ιB ℂ) ⊗ₖ U) *ᵥ swapV v = swapV ((U ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ v) := by
  ext ⟨b, a⟩
  simp only [swapV, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, one_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem traceB_pureState_swapV (v : ιA × ιB → ℂ) :
    traceB (pureState (swapV v)) = traceA (pureState v) := by
  ext i j; simp [traceB_apply, traceA_apply, pureState_apply, swapV]

/-- The mirror image of `exists_unitary_B`: a unitary `U` on `A` with
`‖(U ⊗ I) ψ - φ‖² ≤ ‖tr_A ψψ† - tr_A φφ†‖₁` (BVY line 1318, `eq:ux_bound`). -/
theorem exists_unitary_A (ψ φ : ιA × ιB → ℂ) (hψ : vnorm ψ = 0 ∨ vnorm ψ = 1)
    (hφ : vnorm φ = 0 ∨ vnorm φ = 1) :
    ∃ U : Matrix.unitaryGroup ιA ℂ,
      vnorm (((U : Matrix ιA ιA ℂ) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ ψ - φ) ^ 2 ≤
        traceNorm (traceA (pureState ψ) - traceA (pureState φ)) := by
  obtain ⟨U, hU⟩ := exists_unitary_B (swapV ψ) (swapV φ) (by rwa [vnorm_swapV])
    (by rwa [vnorm_swapV])
  refine ⟨U, ?_⟩
  rw [one_kron_mulVec_swapV, traceB_pureState_swapV, traceB_pureState_swapV] at hU
  rwa [← vnorm_swapV]

end MIPStar.BVY4.L42
