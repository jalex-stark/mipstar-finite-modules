import LeanMipstar.QInfo.EntropyMono
import LeanMipstar.QInfo.Mono.Variational

/-!
# Monotonicity of quantum relative entropy under partial trace

We prove `MIPStar.QInfo.relEntropyMonotone : RelEntropyMonotone`.

## Route

No twirl and no joint convexity are needed. For positive semidefinite `ρ`, `σ` with
`supp ρ ⊆ supp σ` and eigenbases `(uᵢ, pᵢ)`, `(vⱼ, qⱼ)`:

1. `relEnt_mul_log_eq_integral`: `D(ρ‖σ) · ln 2 = ∫₀^∞ intgd(s) ds` with
   `intgd(s) = ∑ᵢⱼ |⟨uᵢ, vⱼ⟩|² (pᵢ² / (qⱼ + s pᵢ) - pᵢ / (1 + s))`, termwise from the scalar
   identity `p ln p - p ln q = ∫₀^∞ (p² / (q + s p) - p / (1 + s)) ds` (degenerate terms vanish
   by the support condition).
2. `intgd(s) = sup_X varFun ρ σ s X` (`Mono.Variational`), where
   `varFun ρ σ s X = 2 Re Tr(Xᴴ ρ) - Tr(Xᴴ X σ) - s Tr(Xᴴ ρ X) - Tr ρ / (1 + s)`.
3. `varFun ρ_A σ_A s X = varFun ρ σ s (X ⊗ 1)` by duality of the partial trace, so the supremum
   for the reduced states is at most the one for the full states, for every `s > 0`;
   integrating gives the result.
-/

open Matrix MeasureTheory Set
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.QInfo

namespace Mono

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `D(ρ‖σ) ln 2` as a double sum over two eigenbases (natural logarithm). -/
lemma relEntReal_mul_log_eq {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (E : EigenONB ρ n) (F : EigenONB σ n) :
    relEntReal ρ σ * Real.log entLogBase = ∑ i, ∑ j, Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j) *
      (E.val i * Real.log (E.val i) - E.val i * Real.log (F.val j)) := by
  have hl := log_entLogBase_pos.ne'
  set P : n → n → ℝ := fun i j => Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j)
  have h1 : ∑ i, ∑ j, P i j * (E.val i * Real.log (E.val i)) =
      ∑ i, E.val i * Real.log (E.val i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sum_normSq_row E F i, one_mul]
  have h2 : ∑ i, ∑ j, P i j * (E.val i * Real.log (F.val j)) =
      ∑ j, Real.log (F.val j) * ∑ i, E.val i * P i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h3 : ∑ i, ∑ j, P i j * (E.val i * Real.log (E.val i) - E.val i * Real.log (F.val j)) =
      ∑ i, ∑ j, P i j * (E.val i * Real.log (E.val i)) -
        ∑ i, ∑ j, P i j * (E.val i * Real.log (F.val j)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h3, h1, h2, relEntReal_eq hρ hσ E F]
  simp only [E.re_dotProduct_mulVec, Real.logb]
  rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    rfl

/-- Degenerate terms: if `qⱼ = 0` then `|⟨uᵢ, vⱼ⟩|² pᵢ = 0`, by `supp ρ ⊆ supp σ`. -/
lemma normSq_mul_val_eq_zero {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hsupp : SuppLE ρ σ)
    (E : EigenONB ρ n) (F : EigenONB σ n) (i j : n) (hj : F.val j = 0) :
    Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j) * E.val i = 0 := by
  have h1 : σ *ᵥ F.vec j = 0 := by rw [F.eigen, hj]; simp
  have h2 := hsupp _ h1
  have h3 : ∑ i, E.val i * Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j) = 0 := by
    rw [← E.re_dotProduct_mulVec, h2]; simp
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (eval_nonneg hρ E i) (Complex.normSq_nonneg _))] at h3
  rw [mul_comm]; exact h3 i (Finset.mem_univ _)

/-- **Integral representation of the relative entropy**:
`D(ρ‖σ) ln 2 = ∫₀^∞ intgd E F s ds` (and the integrand is integrable), for positive
semidefinite `ρ`, `σ` with `supp ρ ⊆ supp σ`. -/
theorem integral_intgd {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : SuppLE ρ σ) (E : EigenONB ρ n) (F : EigenONB σ n) :
    IntegrableOn (intgd E F) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), intgd E F s = relEntReal ρ σ * Real.log entLogBase := by
  have key := fun i j => integral_logRatio_weighted
    (P := Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j)) (eval_nonneg hρ E i)
    (eval_nonneg hσ F j) (normSq_mul_val_eq_zero hρ hsupp E F i j)
  have hint : ∀ i, IntegrableOn (fun s => ∑ j, Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j) *
      (E.val i ^ 2 / (F.val j + s * E.val i) - E.val i / (1 + s))) (Ioi 0) :=
    fun i => integrable_finset_sum _ fun j _ => (key i j).1
  refine ⟨integrable_finset_sum _ fun i _ => hint i, ?_⟩
  rw [relEntReal_mul_log_eq hρ.1 hσ.1 E F]
  unfold intgd
  rw [integral_finset_sum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (key i j).1]
  exact Finset.sum_congr rfl fun j _ => (key i j).2

end Mono

open Mono

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Support inclusion passes to the reduced states. -/
theorem suppLE_traceB {ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) : SuppLE (traceB ρ) (traceB σ) := by
  intro v hv
  have hz : ∀ b : ιB, σ *ᵥ (embB (ιA := ιA) b *ᵥ v) = 0 := by
    intro b
    rw [← hσ.dotProduct_mulVec_zero_iff]
    have hsum : ∑ b : ιB, star (embB (ιA := ιA) b *ᵥ v) ⬝ᵥ (σ *ᵥ (embB b *ᵥ v)) = 0 := by
      have : star v ⬝ᵥ (traceB σ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      rw [traceB_eq_sum, sum_mulVec, dotProduct_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mulVec_mulVec, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec]
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => hσ.dotProduct_mulVec_nonneg _)).1 hsum b (Finset.mem_univ _)
  rw [traceB_eq_sum, sum_mulVec]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (hz b), mulVec_zero]

/-- The variational objective is compatible with the partial trace:
`varFun ρ_A σ_A s X = varFun ρ σ s (X ⊗ 1)`. -/
theorem varFun_kronecker_one (ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ) (s : ℝ)
    (X : Matrix ιA ιA ℂ) :
    varFun ρ σ s (X ⊗ₖ (1 : Matrix ιB ιB ℂ)) = varFun (traceB ρ) (traceB σ) s X := by
  have hc : (X ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ = Xᴴ ⊗ₖ (1 : Matrix ιB ιB ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have e1 : ((X ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ * ρ).trace = (Xᴴ * traceB ρ).trace := by
    rw [hc, trace_kronecker_one_mul]
  have e2 : ((X ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ * ((X ⊗ₖ (1 : Matrix ιB ιB ℂ)) * σ)).trace =
      (Xᴴ * (X * traceB σ)).trace := by
    rw [hc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, trace_kronecker_one_mul,
      Matrix.mul_assoc]
  have e3 : ((X ⊗ₖ (1 : Matrix ιB ιB ℂ))ᴴ * (ρ * (X ⊗ₖ (1 : Matrix ιB ιB ℂ)))).trace =
      (Xᴴ * (traceB ρ * X)).trace := by
    rw [hc, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm, ← mul_kronecker_mul,
      Matrix.mul_one, trace_kronecker_one_mul, Matrix.mul_assoc X, trace_mul_comm X,
      Matrix.mul_assoc]
  unfold varFun
  rw [e1, e2, e3, trace_traceB]

/-- Monotonicity of `relEntReal` under partial trace, for positive semidefinite `ρ`, `σ` with
`supp ρ ⊆ supp σ` (traces need not be `1`). -/
theorem relEntReal_traceB_le {ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    relEntReal (traceB ρ) (traceB σ) ≤ relEntReal ρ σ := by
  have hρA := PosSemidef.traceB hρ
  have hσA := PosSemidef.traceB hσ
  obtain ⟨i1, e1⟩ := integral_intgd hρ hσ h (eigenONB hρ.1) (eigenONB hσ.1)
  obtain ⟨i2, e2⟩ := integral_intgd hρA hσA (suppLE_traceB hσ h)
    (eigenONB hρA.1) (eigenONB hσA.1)
  have hle := setIntegral_mono_on i2 i1 measurableSet_Ioi fun s (hs : 0 < s) => by
    obtain ⟨X, hX⟩ := exists_varFun_eq_intgd hρA hσA (eigenONB hρA.1) (eigenONB hσA.1) hs
    rw [← hX, ← varFun_kronecker_one]
    exact varFun_le_intgd hρ hσ (eigenONB hρ.1) (eigenONB hσ.1) hs _
  rw [e1, e2] at hle
  exact le_of_mul_le_mul_right hle log_entLogBase_pos

/-- **Monotonicity of quantum relative entropy under partial trace** (Lieb–Ruskai):
`D(tr_B ρ ‖ tr_B σ) ≤ D(ρ ‖ σ)` for all density matrices. -/
theorem relEntropyMonotone : RelEntropyMonotone := by
  intro ιA ιB _ _ _ _ ρ σ hρ hσ
  unfold relEnt
  by_cases h : SuppLE ρ σ
  · rw [if_pos h, if_pos (suppLE_traceB hσ.1 h)]
    exact EReal.coe_le_coe_iff.2 (relEntReal_traceB_le hρ.1 hσ.1 h)
  · rw [if_neg h]
    exact le_top

end MIPStar.QInfo
