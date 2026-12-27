import LeanMipstar.QInfo.EntropySSA

/-!
# Relative entropy against a dominating state (BVY `prop:relative_min_entropy_chain_rule2`)

BVY line 984 states: if `D(ρ‖σ) ≤ λ₁` and `D_∞(σ‖τ) ≤ λ₂` then `D_∞(ρ‖τ) ≤ λ₁ + λ₂`. Its proof
(and its only use, line 1158) give and need the weaker conclusion `D(ρ‖τ) ≤ λ₁ + λ₂`, with the
relative entropy `D` on the left rather than the max-relative entropy `D_∞`. The `D_∞` conclusion
is false in general (take `σ = τ`, `λ₂ = 0`: it would say `D_∞(ρ‖σ) ≤ D(ρ‖σ)`). We formalize the
`D` version, `relEnt_le_add_of_le_smul`, with the hypothesis `D_∞(σ‖τ) ≤ λ` written through the
paper's definition (line 908) as `σ ≤ 2^λ τ` in the Loewner order.

Proof: with `p = 2^{-λ}` write `τ = p σ + (1 - p) ω` for a state `ω`; the classical-quantum states
`|1⟩⟨1| ⊗ ρ` and `p |1⟩⟨1| ⊗ σ + (1 - p) |0⟩⟨0| ⊗ ω` have relative entropy `log(1/p) + D(ρ‖σ)`
(`relEnt_cqState`), and tracing out the classical register gives `ρ` and `τ`
(monotonicity, `relEntropyMonotone`). This avoids the operator monotonicity of `log`.
-/

open Matrix Real
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

/-- Swapping the two tensor factors turns `traceB` into `traceA`. -/
lemma traceB_reindex_prodComm {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceB (reindex (Equiv.prodComm ιA ιB) (Equiv.prodComm ιA ιB) ρ) = traceA ρ := by
  ext i j
  simp [traceB_apply, traceA_apply]

/-- Monotonicity of relative entropy under the partial trace over the first factor. -/
theorem relEnt_traceA_le {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : relEnt (traceA ρ) (traceA σ) ≤ relEnt ρ σ := by
  rw [← traceB_reindex_prodComm, ← traceB_reindex_prodComm,
    ← relEnt_reindex (Equiv.prodComm ιA ιB) hρ.1.isHermitian hσ.1.isHermitian]
  exact relEntropyMonotone _ _ _ _ (isDensity_reindex _ hρ) (isDensity_reindex _ hσ)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- BVY `prop:relative_min_entropy_chain_rule2` (line 984), in the form its proof gives and its
use (line 1158) needs: if `σ ≤ 2^λ τ` (that is, `D_∞(σ‖τ) ≤ λ`), then
`D(ρ‖τ) ≤ D(ρ‖σ) + λ`. The paper's conclusion `D_∞(ρ‖τ) ≤ …` is false in general. -/
theorem relEnt_le_add_of_le_smul {ρ σ τ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hτ : IsDensity τ) {l : ℝ} (h : ((((2 : ℝ) ^ l : ℝ) : ℂ) • τ - σ).PosSemidef) :
    relEnt ρ τ ≤ relEnt ρ σ + (l : EReal) := by
  set p : ℝ := (2 : ℝ) ^ (-l) with hp
  have hp0 : 0 < p := by positivity
  have hpl : p * (2 : ℝ) ^ l = 1 := by
    rw [hp, ← rpow_add two_pos, neg_add_cancel, rpow_zero]
  have hA : (τ - (p : ℂ) • σ).PosSemidef := by
    have := h.smul (show (0 : ℂ) ≤ (p : ℂ) from Complex.zero_le_real.2 hp0.le)
    convert this using 1
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, hpl, Complex.ofReal_one, one_smul]
  have htrA : (τ - (p : ℂ) • σ).trace = ((1 - p : ℝ) : ℂ) := by
    rw [trace_sub, trace_smul, hτ.2, hσ.2, smul_eq_mul, mul_one]; push_cast; ring
  have hp1 : p ≤ 1 := by
    have := hA.trace_nonneg
    rw [htrA, Complex.zero_le_real] at this
    linarith
  have hl0 : 0 ≤ l := by
    have h2 : (2 : ℝ) ^ (-l) ≤ (2 : ℝ) ^ (0 : ℝ) := by rw [rpow_zero]; exact hp1
    have := (rpow_le_rpow_left_iff one_lt_two).1 h2
    linarith
  rcases hp1.eq_or_lt with hpe | hplt
  · -- `p = 1`: then `τ = σ`
    have hA0 : τ - (p : ℂ) • σ = 0 :=
      hA.trace_eq_zero_iff.1 (by rw [htrA, hpe]; simp)
    rw [hpe, Complex.ofReal_one, one_smul, sub_eq_zero] at hA0
    rw [hA0]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.2 hl0)
  -- `p < 1`: write `τ = p σ + (1 - p) ω`
  have hq0 : 0 < 1 - p := by linarith
  set ω : Matrix n n ℂ := (((1 - p)⁻¹ : ℝ) : ℂ) • (τ - (p : ℂ) • σ) with hωdef
  have hω : IsDensity ω := by
    refine ⟨hA.smul (Complex.zero_le_real.2 (inv_nonneg.2 hq0.le)), ?_⟩
    rw [hωdef, trace_smul, htrA, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hq0.ne',
      Complex.ofReal_one]
  set P : Bool → ℝ := fun b => if b then 1 else 0 with hPdef
  set Q : Bool → ℝ := fun b => if b then p else 1 - p with hQdef
  set ρs : Bool → Matrix n n ℂ := fun b => if b then ρ else ω with hρsdef
  set σs : Bool → Matrix n n ℂ := fun b => if b then σ else ω with hσsdef
  have hP0 : ∀ b, 0 ≤ P b := fun b => by cases b <;> simp [hPdef]
  have hQ0 : ∀ b, 0 ≤ Q b := fun b => by cases b <;> simp [hQdef, hp0.le, hq0.le]
  have hρs : ∀ b, IsDensity (ρs b) := fun b => by cases b <;> simp [hρsdef, hρ, hω]
  have hσs : ∀ b, IsDensity (σs b) := fun b => by cases b <;> simp [hσsdef, hσ, hω]
  have key := relEnt_traceA_le (isDensity_cqState hP0 (by simp [hPdef]) hρs)
    (isDensity_cqState hQ0 (by simp [hQdef]) hσs)
  have hρA : traceA (cqState P ρs) = ρ := by
    rw [traceA_cqState]; simp [hPdef, hρsdef]
  have hτA : traceA (cqState Q σs) = τ := by
    rw [traceA_cqState, Fintype.sum_bool]
    simp only [hQdef, hσsdef, if_true, Bool.false_eq_true, if_false, hωdef, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hq0.ne', Complex.ofReal_one, one_smul]
    abel
  have hkl : klDiv P Q = (l : EReal) := by
    unfold klDiv
    rw [if_pos (fun b hb => by cases b <;> simp_all [hPdef, hp0.ne'])]
    congr 1
    simp only [Fintype.sum_bool, hPdef, hQdef, if_true, Bool.false_eq_true, if_false, zero_mul,
      add_zero, one_mul, one_div, entLogBase, hp, ← rpow_neg two_pos.le, neg_neg]
    exact logb_rpow two_pos (by norm_num)
  rw [hρA, hτA, relEnt_cqState hP0 hρs hσs, hkl, Fintype.sum_bool] at key
  simpa [hPdef, hρsdef, hσsdef, add_comm] using key

end MIPStar.QInfo
