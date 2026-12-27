import LeanMipstar.ParRep.L43Link
import LeanMipstar.ParRep.L42Purify
import LeanMipstar.ParRep.L42Statements
import LeanMipstar.QInfo.EntropyRaz
import LeanMipstar.QInfo.EntropyMaxRel
import LeanMipstar.QInfo.EntropyGibbs
import LeanMipstar.QInfo.EntropySSA
import LeanMipstar.QInfo.EntropyCQ

/-!
# Generic quantum-information steps for BVY `claim:xi-change-x` (anchoring paper, line 1115)

The proof of `claim:xi-change-x` (lines 1115–1165) applies quantum Raz's lemma
(`lem:quantum_raz`) to a classical-quantum state `Z⁻¹ ∑_z P(z) |z⟩⟨z| ⊗ M_z` whose classical
register is a product distribution, and bounds the max-relative entropy of `M` against a
dominating operator `R`. This file packages that step generically:

* `genState`, `genZ`: the normalised cq-state and its normaliser.
* `razMarg_genState`: its single-register marginals are again cq-states (conditioning).
* `genRaz`, `genRazR`: `∑_k I(Z_k ; E) ≤ log₂ (tr R / Z)` when `M_z ≤ R` for all `z`.
-/

set_option linter.unusedSectionVars false

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.BVY4.L42.XiX

open QInfo

variable {Y ι : Type} [Fintype Y] [DecidableEq Y] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The trace of a PSD matrix is real. -/
theorem ofReal_trace_re {M : Matrix ι ι ℂ} (h : M.PosSemidef) :
    ((M.trace.re : ℝ) : ℂ) = M.trace := by
  have h0 := (Complex.le_def.1 h.trace_nonneg).2
  exact Complex.ext (by simp) (by simpa using h0)

/-- Normaliser of `genState`. -/
noncomputable def genZ (P : (Fin n → Y) → ℝ) (M : (Fin n → Y) → Matrix ι ι ℂ) : ℝ :=
  ∑ z, P z * (M z).trace.re

/-- `Z⁻¹ ∑_z P(z) |z⟩⟨z| ⊗ M_z`. -/
noncomputable def genState (P : (Fin n → Y) → ℝ) (M : (Fin n → Y) → Matrix ι ι ℂ) :
    Matrix ((Fin n → Y) × ι) ((Fin n → Y) × ι) ℂ :=
  (((genZ P M)⁻¹ : ℝ) : ℂ) • ∑ z, ((P z : ℝ) : ℂ) • (ketBra z ⊗ₖ M z)

/-- `genState` is a `cqState`. -/
theorem genState_eq_cq (P : (Fin n → Y) → ℝ) (M : (Fin n → Y) → Matrix ι ι ℂ) :
    genState P M = cqState (fun z => (genZ P M)⁻¹ * P z) M := by
  rw [genState, cqState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_smul]; push_cast; rfl

/-- Entries of `genState`. -/
theorem genState_apply (P : (Fin n → Y) → ℝ) (M : (Fin n → Y) → Matrix ι ι ℂ)
    (z w : Fin n → Y) (a b : ι) :
    genState P M (z, a) (w, b) =
      if z = w then (((genZ P M)⁻¹ * P z : ℝ) : ℂ) * M z a b else 0 := by
  rw [genState_eq_cq, cqState_apply]

/-- Conditioning `genState` on its `k`-th classical register (BVY line 1271, the conditioned
states of `eq:Xi-def`): if `P(z) 𝟙[z_k = y] = c(y) q(y, z)`, the marginal on `Z_k E` is the
cq-state with weights `∝ c(y) ∑_z q(y,z) tr M_z` and blocks the `q(y, ·)`-averages of `M`. -/
theorem razMarg_genState (P : (Fin n → Y) → ℝ) (M : (Fin n → Y) → Matrix ι ι ℂ) (k : Fin n)
    (c : Y → ℝ) (q : Y → (Fin n → Y) → ℝ)
    (hPq : ∀ y z, P z * (if z k = y then 1 else 0) = c y * q y z)
    (hq0 : ∀ y z, 0 ≤ q y z) (hM : ∀ z, (M z).PosSemidef) :
    razMarg k (genState P M) =
      cqState (L42.normW fun y => c y * ∑ z, q y z * (M z).trace.re)
        (fun y => (((∑ z, q y z * (M z).trace.re)⁻¹ : ℝ) : ℂ) •
          ∑ z, ((q y z : ℝ) : ℂ) • M z) := by
  have hU : ∑ y, c y * ∑ z, q y z * (M z).trace.re = genZ P M := by
    simp only [Finset.mul_sum, ← mul_assoc, ← hPq]
    rw [Finset.sum_comm, genZ]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq]; simp
  ext ⟨y1, a⟩ ⟨y2, b⟩
  rw [cqState_apply]
  simp only [razMarg, Matrix.of_apply, genState_apply]
  have hupd : ∀ z : Fin n → Y, (z = Function.update z k y2) ↔ z k = y2 := fun z => by
    rw [eq_comm, Function.update_eq_self_iff, eq_comm]
  simp only [hupd]
  by_cases h12 : y1 = y2
  · subst h12
    rw [if_pos rfl, L42.normW, hU]
    have hL : ∀ z : Fin n → Y, (if z k = y1 then (if z k = y1 then
        (((genZ P M)⁻¹ * P z : ℝ) : ℂ) * M z a b else 0) else 0) =
        (((genZ P M)⁻¹ * c y1 : ℝ) : ℂ) * (((q y1 z : ℝ) : ℂ) * M z a b) := fun z => by
      have := hPq y1 z
      split_ifs with h
      · rw [h, if_pos rfl, mul_one] at this
        rw [this]; push_cast; ring
      · rw [if_neg h, mul_zero] at this
        rcases mul_eq_zero.1 this.symm with h' | h'
        · rw [h']; simp
        · rw [h']; simp
    simp only [hL, ← Finset.mul_sum]
    set D := ∑ z, q y1 z * (M z).trace.re with hD
    by_cases hD0 : D = 0
    · have hz : ∀ z, ((q y1 z : ℝ) : ℂ) * M z a b = 0 := by
        intro z
        have hnn : ∀ z ∈ Finset.univ, 0 ≤ q y1 z * (M z).trace.re := fun z _ =>
          mul_nonneg (hq0 y1 z) (by
            have := (Complex.le_def.1 (hM z).trace_nonneg).1; simpa using this)
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hD0.symm.symm z (Finset.mem_univ _)
        rcases mul_eq_zero.1 h0 with h | h
        · rw [h]; simp
        · have hMz : M z = 0 := ((hM z).trace_eq_zero_iff).1 (by
            rw [← ofReal_trace_re (hM z), h]; simp)
          rw [hMz]; simp
      simp only [hz, Finset.sum_const_zero, mul_zero, hD0, zero_div]
      simp
    · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      push_cast
      field_simp
  · rw [if_neg h12]
    refine Finset.sum_eq_zero fun z _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h12
    · rfl
    · rfl


/-- A cq-state with nonnegative weights and PSD blocks is PSD. -/
theorem cqState_psd {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℝ}
    {ρ : X → Matrix ι ι ℂ} (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef) :
    (cqState p ρ).PosSemidef :=
  posSemidef_sum _ fun x _ =>
    ((ketBra_posSemidef x).kronecker (hρ x)).smul (Complex.zero_le_real.2 (hp x))

/-- A tensor product of diagonal matrices is diagonal. -/
theorem razKron_diagonal (p : Fin n → Y → ℝ) :
    razKron (fun k => diagonal fun y => ((p k y : ℝ) : ℂ)) =
      diagonal fun z => (((∏ k, p k (z k)) : ℝ) : ℂ) := by
  ext x y
  simp only [razKron, Matrix.of_apply, diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- BVY proof of `claim:xi-change-x` (lines 1120–1150), the Raz step: for a product law
`P = ∏_k p_k` and `M_z ≤ R`, `∑_k I(Z_k ; E)_ρ ≤ log₂ (tr R / Z)` where
`ρ = Z⁻¹ ∑_z P(z) |z⟩⟨z| ⊗ M_z` (`lem:quantum_raz` with `σ_k = p_k`, `σ_E = R / tr R`, and
`D(ρ ‖ σ) ≤ log₂ (tr R / Z)` because `(tr R / Z) σ - ρ ≥ 0`). -/
theorem genRaz (p : Fin n → Y → ℝ) (hp0 : ∀ k y, 0 ≤ p k y) (hp1 : ∀ k, ∑ y, p k y = 1)
    (M : (Fin n → Y) → Matrix ι ι ℂ) (hM : ∀ z, (M z).PosSemidef) (R : Matrix ι ι ℂ)
    (hR : ∀ z, (R - M z).PosSemidef)
    (hZ : 0 < genZ (fun z => ∏ k, p k (z k)) M) :
    ∑ k, mutualInfo (razMarg k (genState (fun z => ∏ k, p k (z k)) M)) ≤
      ((Real.logb 2 (R.trace.re / genZ (fun z => ∏ k, p k (z k)) M) : ℝ) : EReal) := by
  set P : (Fin n → Y) → ℝ := fun z => ∏ k, p k (z k) with hPdef
  set Z := genZ P M with hZdef
  have hP0 : ∀ z, 0 ≤ P z := fun z => Finset.prod_nonneg fun k _ => hp0 k (z k)
  have hP1 : ∑ z, P z = 1 := by
    rw [hPdef]; simp only
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ => hp1 k
  have he0 : ∀ z, 0 ≤ (M z).trace.re := fun z => by
    have := (Complex.le_def.1 (hM z).trace_nonneg).1; simpa using this
  obtain ⟨z0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ.ne'
  have hRpsd : R.PosSemidef := by
    have := (hR z0).add (hM z0); rwa [sub_add_cancel] at this
  set tR := R.trace.re with htR
  have heR : ∀ z, (M z).trace.re ≤ tR := fun z => by
    have := (Complex.le_def.1 (hR z).trace_nonneg).1
    simp only [trace_sub, Complex.sub_re, Complex.zero_re] at this
    linarith
  have hZle : Z ≤ tR := by
    calc Z = ∑ z, P z * (M z).trace.re := rfl
      _ ≤ ∑ z, P z * tR := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (heR z) (hP0 z)
      _ = tR := by rw [← Finset.sum_mul, hP1, one_mul]
  have htR0 : 0 < tR := lt_of_lt_of_le hZ hZle
  set ρ := genState P M with hρdef
  have hρ : IsDensity ρ := by
    rw [hρdef, genState_eq_cq]
    refine ⟨cqState_psd (fun z => mul_nonneg (inv_nonneg.2 hZ.le) (hP0 z)) hM, ?_⟩
    simp only [cqState, trace_sum, trace_smul, trace_kronecker, trace_ketBra, one_mul,
      smul_eq_mul]
    have h : ∀ z, (((Z⁻¹ * P z : ℝ)) : ℂ) * (M z).trace =
        ((Z⁻¹ * (P z * (M z).trace.re) : ℝ) : ℂ) := fun z => by
      rw [← mul_assoc, Complex.ofReal_mul _ (M z).trace.re, ofReal_trace_re (hM z)]
    rw [Finset.sum_congr rfl fun z _ => h z]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum]
    have : ∑ z, P z * (M z).trace.re = Z := rfl
    rw [this, inv_mul_cancel₀ hZ.ne', Complex.ofReal_one]
  set σ : Fin n → Matrix Y Y ℂ := fun k => diagonal fun y => ((p k y : ℝ) : ℂ) with hσdef
  have hσ : ∀ k, IsDensity (σ k) := fun k => by
    refine ⟨posSemidef_diagonal_iff.2 fun y => Complex.zero_le_real.2 (hp0 k y), ?_⟩
    rw [hσdef]; simp only [trace_diagonal]
    exact_mod_cast hp1 k
  set σA : Matrix ι ι ℂ := ((tR⁻¹ : ℝ) : ℂ) • R with hσAdef
  have hσA : IsDensity σA := by
    refine ⟨hRpsd.smul (Complex.zero_le_real.2 (inv_nonneg.2 htR0.le)), ?_⟩
    rw [hσAdef, trace_smul, ← ofReal_trace_re hRpsd, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ htR0.ne', Complex.ofReal_one]
  have hτ : IsDensity (razKron σ ⊗ₖ σA) := by
    rw [hσdef, razKron_diagonal]
    refine ⟨(posSemidef_diagonal_iff.2 fun z => Complex.zero_le_real.2 (hP0 z)).kronecker
      hσA.1, ?_⟩
    rw [trace_kronecker, hσA.2, mul_one, trace_diagonal]
    exact_mod_cast hP1
  have hkey : ((((2 : ℝ) ^ Real.logb 2 (tR / Z) : ℝ) : ℂ) • (razKron σ ⊗ₖ σA) - ρ) =
      cqState (fun z => Z⁻¹ * P z) (fun z => R - M z) := by
    rw [Real.rpow_logb two_pos (by norm_num) (div_pos htR0 hZ), hσdef, razKron_diagonal]
    ext ⟨z, a⟩ ⟨w, b⟩
    rw [cqState_apply, sub_apply, hρdef, genState_apply]
    simp only [smul_apply, kroneckerMap_apply, diagonal_apply, hσAdef, smul_eq_mul, sub_apply]
    split_ifs with h
    · subst h
      rw [show (∏ k, p k (z k)) = P z from rfl, show genZ P M = Z from rfl]
      have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
      have htc : (tR : ℂ) ≠ 0 := by exact_mod_cast htR0.ne'
      push_cast
      field_simp
    · simp
  have hpsd : ((((2 : ℝ) ^ Real.logb 2 (tR / Z) : ℝ) : ℂ) • (razKron σ ⊗ₖ σA) - ρ).PosSemidef := by
    rw [hkey]; exact cqState_psd (fun z => mul_nonneg (inv_nonneg.2 hZ.le) (hP0 z)) hR
  calc ∑ k, mutualInfo (razMarg k ρ) ≤ relEnt ρ (razKron σ ⊗ₖ σA) :=
        sum_mutualInfo_razMarg_le n ρ σ σA hρ hσ hσA
    _ ≤ relEnt ρ ρ + ((Real.logb 2 (tR / Z) : ℝ) : EReal) :=
        relEnt_le_add_of_le_smul hρ hρ hτ hpsd
    _ = ((Real.logb 2 (tR / Z) : ℝ) : EReal) := by rw [relEnt_self, zero_add]

/-- Marginals `razMarg` of a state are states. -/
theorem isDensity_razMarg {n : ℕ} (k : Fin n) {ρ : Matrix ((Fin n → Y) × ι) ((Fin n → Y) × ι) ℂ}
    (hρ : IsDensity ρ) : IsDensity (razMarg k ρ) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    have hρ' := isDensity_reindex (razSplit Y ι n) hρ
    induction k using Fin.cases with
    | zero =>
      rw [← traceMid_razSplit, ← traceB_reindex_ssa]
      exact IsDensity.traceB (isDensity_reindex _ hρ')
    | succ k =>
      rw [← traceA_razSplit]; exact ih k (IsDensity.traceA hρ')

/-- The mutual information of a state is a nonnegative real. -/
theorem mi_coe_toReal {ρ : Matrix (Y × ι) (Y × ι) ℂ} (hρ : IsDensity ρ) :
    ((mutualInfo ρ).toReal : EReal) = mutualInfo ρ ∧ 0 ≤ (mutualInfo ρ).toReal := by
  have h := mutualInfo_eq_coe hρ.1
  have h0 := mutualInfo_nonneg hρ
  rw [h] at h0 ⊢
  exact ⟨by rw [EReal.toReal_coe], by rw [EReal.toReal_coe]; exact_mod_cast h0⟩

/-- `genState` is a state when its normaliser is positive. -/
theorem genState_isDensity (P : (Fin n → Y) → ℝ) (hP0 : ∀ z, 0 ≤ P z)
    (M : (Fin n → Y) → Matrix ι ι ℂ) (hM : ∀ z, (M z).PosSemidef) (hZ : 0 < genZ P M) :
    IsDensity (genState P M) := by
  rw [genState_eq_cq]
  refine ⟨cqState_psd (fun z => mul_nonneg (inv_nonneg.2 hZ.le) (hP0 z)) hM, ?_⟩
  simp only [cqState, trace_sum, trace_smul, trace_kronecker, trace_ketBra, one_mul,
    smul_eq_mul]
  have h : ∀ z, ((((genZ P M)⁻¹ * P z : ℝ)) : ℂ) * (M z).trace =
      (((genZ P M)⁻¹ * (P z * (M z).trace.re) : ℝ) : ℂ) := fun z => by
    rw [← mul_assoc, Complex.ofReal_mul _ (M z).trace.re, ofReal_trace_re (hM z)]
  rw [Finset.sum_congr rfl fun z _ => h z]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum]
  have : ∑ z, P z * (M z).trace.re = genZ P M := rfl
  rw [this, inv_mul_cancel₀ hZ.ne', Complex.ofReal_one]

/-- Real form of `genRaz`: the mutual informations are finite and nonnegative. -/
theorem genRazR (p : Fin n → Y → ℝ) (hp0 : ∀ k y, 0 ≤ p k y) (hp1 : ∀ k, ∑ y, p k y = 1)
    (M : (Fin n → Y) → Matrix ι ι ℂ) (hM : ∀ z, (M z).PosSemidef) (R : Matrix ι ι ℂ)
    (hR : ∀ z, (R - M z).PosSemidef)
    (hZ : 0 < genZ (fun z => ∏ k, p k (z k)) M) :
    ∑ k, (mutualInfo (razMarg k (genState (fun z => ∏ k, p k (z k)) M))).toReal ≤
      Real.logb 2 (R.trace.re / genZ (fun z => ∏ k, p k (z k)) M) := by
  have hρ := genState_isDensity _ (fun z => Finset.prod_nonneg fun k _ => hp0 k (z k)) M hM hZ
  have h := genRaz p hp0 hp1 M hM R hR hZ
  rw [← Finset.sum_congr rfl fun k _ => (mi_coe_toReal (isDensity_razMarg k hρ)).1,
    ← ereal_coe_finset_sum] at h
  exact EReal.coe_le_coe_iff.1 h

end MIPStar.BVY4.L42.XiX
