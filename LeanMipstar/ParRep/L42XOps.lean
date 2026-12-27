import LeanMipstar.ParRep.L42XQI

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Operator helpers for BVY `claim:xi-change-x`

Trace and complement identities for the reduced pure states `tr_B (√S ⊗ √T)[ψ]` used in the
proof of `claim:xi-change-x` (anchoring paper, lines 1115–1165).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.BVY4.L42.XiX

open SkewReal BVYStates GammaReal QInfo

section Ops

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- `tr tr_B(√S⊗√T)[ψ] = ⟨ψ|S⊗T|ψ⟩` (line 1275, `claim:xi-change-x`). -/
theorem re_trace_traceB_pure {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) (ψ : ιA × ιB → ℂ) :
    (traceB (pureState (phiState S T ψ))).trace.re = expect ψ (S ⊗ₖ T) := by
  have h0 : 0 ≤ (star (phiState S T ψ) ⬝ᵥ phiState S T ψ).re := by
    have := (Complex.le_def.1 (pureState_posSemidef (phiState S T ψ)).trace_nonneg).1
    rw [trace_pureState] at this; simpa using this
  rw [trace_traceB, ← gammaN_sq hS hT ψ, gammaN, Real.sq_sqrt h0, trace_pureState]

/-- `tr tr_A(√S⊗√T)[ψ] = ⟨ψ|S⊗T|ψ⟩` (line 1275, `claim:xi-change-x`). -/
theorem re_trace_traceA_pure {S : Matrix ιA ιA ℂ} {T : Matrix ιB ιB ℂ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) (ψ : ιA × ιB → ℂ) :
    (traceA (pureState (phiState S T ψ))).trace.re = expect ψ (S ⊗ₖ T) := by
  have h0 : 0 ≤ (star (phiState S T ψ) ⬝ᵥ phiState S T ψ).re := by
    have := (Complex.le_def.1 (pureState_posSemidef (phiState S T ψ)).trace_nonneg).1
    rw [trace_pureState] at this; simpa using this
  rw [trace_traceA, ← gammaN_sq hS hT ψ, gammaN, Real.sq_sqrt h0, trace_pureState]

/-- Complement identity behind `eq:claim23-2` (`claim:xi-change-x`). -/
theorem traceB_pure_sub (S : Matrix ιA ιA ℂ) {T : Matrix ιB ιB ℂ} (hT : T.PosSemidef)
    (h1T : (1 - T).PosSemidef) (ψ : ιA × ιB → ℂ) :
    traceB (pureState (phiState S 1 ψ)) - traceB (pureState (phiState S T ψ)) =
      traceB (pureState (phiState S (1 - T) ψ)) := by
  rw [traceB_pure_phiState S PosSemidef.one, traceB_pure_phiState S hT,
    traceB_pure_phiState S h1T, transpose_sub]
  simp only [Matrix.mul_sub, Matrix.sub_mul]

/-- `E_B` complement identity (`eq:claim23-2b`, `claim:xi-change-x`). -/
theorem traceA_pure_sub {S : Matrix ιA ιA ℂ} (T : Matrix ιB ιB ℂ) (hS : S.PosSemidef)
    (h1S : (1 - S).PosSemidef) (ψ : ιA × ιB → ℂ) :
    traceA (pureState (phiState 1 T ψ)) - traceA (pureState (phiState S T ψ)) =
      traceA (pureState (phiState (1 - S) T ψ)) := by
  rw [traceA_pure_phiState T PosSemidef.one, traceA_pure_phiState T hS,
    traceA_pure_phiState T h1S, transpose_sub]
  simp only [Matrix.mul_sub, Matrix.sub_mul]

/-- `1 - A(a_C) ⪰ 0` (`eq:a-bomega-def`, `claim:xi-change-x`). -/
theorem one_sub_margOp_psd {Ans Z : Type} [Fintype Ans] [DecidableEq Z] (π : Ans → Z)
    (P : MIPStar.POVM Ans ιA) (z : Z) : (1 - margOp π P.E z).PosSemidef := by
  have h : 1 - margOp π P.E z = ∑ a ∈ Finset.univ.filter (fun a => ¬ π a = z), P.E a := by
    rw [← P.sum_eq_one, margOp, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a => π a = z)]
    abel
  rw [h]; exact posSemidef_sum _ fun a _ => P.posSemidef a

end Ops

end MIPStar.BVY4.L42.XiX
