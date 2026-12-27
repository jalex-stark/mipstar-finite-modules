import LeanMipstar.QInfo.EntropyTensor

/-!
# Quantum Gibbs inequality and additivity of relative entropy (BVY, Section 4.1)

* `relEnt_kronecker_eq`: `D(ρ^{AB} ‖ σ ⊗ τ) = I(A:B)_ρ + D(ρ^A ‖ σ) + D(ρ^B ‖ τ)`.
* `mutualInfo_le_relEnt_kronecker`: `prop:divergence_gibbs_inequality` (BVY line 998).
* `relEnt_kronecker_kronecker`: `D(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)`.
* `mutualInfo_nonneg`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma relEnt_ne_bot (ρ σ : Matrix n n ℂ) : relEnt ρ σ ≠ ⊥ := by
  unfold relEnt; split_ifs <;> simp

lemma suppLE_refl (ρ : Matrix n n ℂ) : SuppLE ρ ρ := fun _ h => h

lemma relEntReal_eq_sub (ρ σ : Matrix n n ℂ) :
    relEntReal ρ σ = (ρ * logM ρ).trace.re - (ρ * logM σ).trace.re := by
  rw [relEntReal, mul_sub, trace_sub, Complex.sub_re]

/-- `D(ρ‖ρ) = 0`. -/
theorem relEnt_self (ρ : Matrix n n ℂ) : relEnt ρ ρ = 0 := by
  rw [relEnt, if_pos (suppLE_refl ρ), relEntReal, sub_self, mul_zero, trace_zero,
    Complex.zero_re, EReal.coe_zero]

section Bipartite

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

lemma mutualInfo_ne_bot (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : mutualInfo ρ ≠ ⊥ :=
  relEnt_ne_bot _ _

/-- The real identity behind the quantum Gibbs inequality (BVY line 1003). -/
lemma relEntReal_kronecker {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {σ : Matrix ιA ιA ℂ}
    {τ : Matrix ιB ιB ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) (hτ : τ.IsHermitian)
    (h1 : SuppLE (traceB ρ) σ) (h2 : SuppLE (traceA ρ) τ) :
    relEntReal ρ (σ ⊗ₖ τ) = relEntReal ρ (traceB ρ ⊗ₖ traceA ρ) +
      relEntReal (traceB ρ) σ + relEntReal (traceA ρ) τ := by
  simp only [relEntReal_eq_sub]
  rw [trace_mul_logM_kronecker hρ hσ hτ h1 h2,
    trace_mul_logM_kronecker hρ (PosSemidef.traceB hρ).1 (PosSemidef.traceA hρ).1
      (suppLE_refl _) (suppLE_refl _)]
  simp only [Complex.add_re]
  ring

/-- `D(ρ^{AB} ‖ σ ⊗ τ) = I(A:B)_ρ + D(ρ^A ‖ σ) + D(ρ^B ‖ τ)` for `ρ ⪰ 0` and Hermitian `σ`, `τ`
(the identity in the proof of `prop:divergence_gibbs_inequality`, BVY line 1003, including the
infinite cases). -/
theorem relEnt_kronecker_eq {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {σ : Matrix ιA ιA ℂ}
    {τ : Matrix ιB ιB ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) (hτ : τ.IsHermitian) :
    relEnt ρ (σ ⊗ₖ τ) = mutualInfo ρ + relEnt (traceB ρ) σ + relEnt (traceA ρ) τ := by
  have hI : SuppLE ρ (traceB ρ ⊗ₖ traceA ρ) :=
    suppLE_kron hρ (PosSemidef.traceB hρ).1 (PosSemidef.traceA hρ).1 (suppLE_refl _) (suppLE_refl _)
  by_cases h1 : SuppLE (traceB ρ) σ
  · by_cases h2 : SuppLE (traceA ρ) τ
    · rw [relEnt, if_pos (suppLE_kron hρ hσ hτ h1 h2), mutualInfo, relEnt, if_pos hI,
        relEnt, if_pos h1, relEnt, if_pos h2, relEntReal_kronecker hρ hσ hτ h1 h2]
      simp only [EReal.coe_add]
    · have : relEnt (traceA ρ) τ = ⊤ := by rw [relEnt, if_neg h2]
      rw [this, EReal.add_top_of_ne_bot, relEnt, if_neg fun h => h2 (suppLE_traceA_of_kron h)]
      exact EReal.add_ne_bot_iff.2 ⟨relEnt_ne_bot _ _, relEnt_ne_bot _ _⟩
  · have : relEnt (traceB ρ) σ = ⊤ := by rw [relEnt, if_neg h1]
    rw [this, EReal.add_top_of_ne_bot (mutualInfo_ne_bot ρ), EReal.top_add_of_ne_bot
      (relEnt_ne_bot _ _), relEnt, if_neg fun h => h1 (suppLE_traceB_of_kron h)]

/-- **`prop:divergence_gibbs_inequality`** (BVY line 998, quantum Gibbs inequality): for states
`ρ^{AB}`, `σ^A`, `τ^B`, `D(ρ^{AB} ‖ σ^A ⊗ τ^B) ≥ I(A:B)_ρ`. -/
theorem mutualInfo_le_relEnt_kronecker {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    {σ : Matrix ιA ιA ℂ} {τ : Matrix ιB ιB ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hτ : IsDensity τ) : mutualInfo ρ ≤ relEnt ρ (σ ⊗ₖ τ) := by
  rw [relEnt_kronecker_eq hρ.1 hσ.isHermitian hτ.isHermitian, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg (relEnt_nonneg hρ.traceB hσ)
    (relEnt_nonneg hρ.traceA hτ))

/-- Additivity: `D(ρ₁ ⊗ ρ₂ ‖ σ₁ ⊗ σ₂) = D(ρ₁ ‖ σ₁) + D(ρ₂ ‖ σ₂)` for density matrices `ρᵢ` and
Hermitian `σᵢ`. -/
theorem relEnt_kronecker_kronecker {ρ₁ σ₁ : Matrix ιA ιA ℂ} {ρ₂ σ₂ : Matrix ιB ιB ℂ}
    (hρ₁ : IsDensity ρ₁) (hρ₂ : IsDensity ρ₂) (hσ₁ : σ₁.IsHermitian) (hσ₂ : σ₂.IsHermitian) :
    relEnt (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) = relEnt ρ₁ σ₁ + relEnt ρ₂ σ₂ := by
  have hB : traceB (ρ₁ ⊗ₖ ρ₂) = ρ₁ := by rw [traceB_kronecker, hρ₂.2, one_smul]
  have hA : traceA (ρ₁ ⊗ₖ ρ₂) = ρ₂ := by rw [traceA_kronecker, hρ₁.2, one_smul]
  have hpsd : (ρ₁ ⊗ₖ ρ₂).PosSemidef := hρ₁.1.kronecker hρ₂.1
  rw [relEnt_kronecker_eq hpsd hσ₁ hσ₂, mutualInfo, hA, hB, relEnt_self, zero_add]

/-- `I(A:B)_ρ ≥ 0` for a bipartite state. -/
theorem mutualInfo_nonneg {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hρ : IsDensity ρ) :
    0 ≤ mutualInfo ρ :=
  relEnt_nonneg hρ (by
    have := (hρ.traceB.1.kronecker hρ.traceA.1)
    refine ⟨this, ?_⟩
    rw [trace_kronecker, hρ.traceB.2, hρ.traceA.2, mul_one])

end Bipartite

end MIPStar.QInfo
