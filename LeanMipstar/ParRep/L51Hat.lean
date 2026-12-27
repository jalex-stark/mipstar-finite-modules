import LeanMipstar.ParRep.Section4Basic

/-!
# The operators `Â`, `B̂` of BVY `lem:anchorpr_main_lemma` (line 1610)

For a positive semidefinite `P` let `Π_P = P^{-1/2} P P^{-1/2}` (`supportProj`), with the
pseudo-inverse square root `pinvSqrt`. It is the projection onto the support of `P`
(`cfc 𝟙[t ≠ 0]`), `0 ≤ Π_P ≤ 1`, `P^{1/2} P^{-1/2} = Π_P`, and `Π_P M Π_P = M` whenever
`0 ≤ M ≤ P` (`supportProj_conj_eq`).

Consequences for the main lemma (the first and last items are proved in `L51HatBVY.lean`):

* `sum_hatA`: `∑_{a_i} Â_{r,x}(a_i) = Π_{A_{ω,x}(a_C)}`, so `∑_{a_i} Â_{r,x}(a_i) ≤ 1`
  (`sum_hatA_le_one`); the same for `B̂`. Thus `{Â_{r,x}(a_i)}` is a sub-POVM, as the paper
  says ("a POVM on the support of `A_{ω,x}(a_C)`").
* `expect_phiTilde_pinv`: `⟨Φ̃| P^{-1/2} M P^{-1/2} ⊗ Q^{-1/2} N Q^{-1/2} |Φ̃⟩ = γ⁻² ⟨ψ|M ⊗ N|ψ⟩`
  for `0 ≤ M ≤ P`, `0 ≤ N ≤ Q`, `Φ̃ = Φ̃(P, Q, ψ)`.
* `hatAc`, `hatBc`: completing `Â` to a POVM by adding `1 - Π` to one outcome `a₀`; these are
  POVMs (`hatAc_posSemidef`, `sum_hatAc`), and on the state `Φ̃_{r,x,y}` the completed
  measurement has the same statistics as `Â ⊗ B̂` (`expect_phiT_hatAc_hatBc`).
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

namespace L51

open SkewReal BVYStates GammaReal Skew.SkewSetup

section Proj

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The support projection `Π_P = P^{-1/2} P P^{-1/2}` of a positive semidefinite `P`. -/
noncomputable def supportProj (P : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  pinvSqrt P * P * pinvSqrt P

/-- Every real function is continuous on the (finite) spectrum of a matrix. -/
theorem continuousOn_spectrum (P : Matrix κ κ ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ P) :=
  (Matrix.finite_real_spectrum (A := P)).continuousOn f

/-- `Π_P = cfc 𝟙[t ≠ 0] P`. -/
theorem supportProj_eq_cfc {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    supportProj P = cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) P := by
  have hsa : IsSelfAdjoint P := hP.1
  unfold supportProj pinvSqrt
  have hid : cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) P * P * cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) P
      = cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) P * cfc (fun t : ℝ => t) P *
        cfc (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) P := by rw [cfc_id' ℝ P]
  rw [hid, ← cfc_mul _ _ P (continuousOn_spectrum P _) (continuousOn_spectrum P _),
    ← cfc_mul _ _ P (continuousOn_spectrum P _) (continuousOn_spectrum P _)]
  refine cfc_congr fun t ht => ?_
  have h0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP.nonneg ht
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · rw [if_neg h.ne']
    have : t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
      rw [← Real.rpow_add h]; norm_num [Real.rpow_neg_one]
    calc t ^ (-(1 / 2 : ℝ)) * t * t ^ (-(1 / 2 : ℝ))
        = (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * t := by ring
      _ = 1 := by rw [this, inv_mul_cancel₀ h.ne']

theorem supportProj_isSelfAdjoint {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    IsSelfAdjoint (supportProj P) := by
  rw [supportProj_eq_cfc hP]; exact cfc_predicate _ _

theorem supportProj_conjTranspose {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    (supportProj P)ᴴ = supportProj P :=
  (supportProj_isSelfAdjoint hP).star_eq

/-- `0 ≤ Π_P`. -/
theorem supportProj_nonneg {P : Matrix κ κ ℂ} (hP : P.PosSemidef) : 0 ≤ supportProj P := by
  rw [supportProj_eq_cfc hP]; exact cfc_nonneg fun t _ => by split_ifs <;> norm_num

/-- `Π_P ≤ 1`. -/
theorem supportProj_le_one {P : Matrix κ κ ℂ} (hP : P.PosSemidef) : supportProj P ≤ 1 := by
  rw [supportProj_eq_cfc hP]; exact cfc_le_one _ _ fun t _ => by split_ifs <;> norm_num

/-- `P Π_P = P`. -/
theorem mul_supportProj {P : Matrix κ κ ℂ} (hP : P.PosSemidef) : P * supportProj P = P := by
  have hsa : IsSelfAdjoint P := hP.1
  rw [supportProj_eq_cfc hP]
  conv_lhs => arg 1; rw [← cfc_id' ℝ P]
  rw [← cfc_mul _ _ P (continuousOn_spectrum P _) (continuousOn_spectrum P _)]
  conv_rhs => rw [← cfc_id' ℝ P]
  refine cfc_congr fun t _ => ?_
  by_cases h : t = 0 <;> simp [h]

/-- `P^{1/2} = cfc √ P`. -/
theorem sqrt_eq_cfc_real {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    CFC.sqrt P = cfc Real.sqrt P := by
  have hsa : IsSelfAdjoint P := hP.1
  rw [CFC.sqrt_eq_real_sqrt P hP.nonneg, cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn)]

/-- `P^{1/2} P^{-1/2} = Π_P`. -/
theorem sqrt_mul_pinvSqrt {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    CFC.sqrt P * pinvSqrt P = supportProj P := by
  have hsa : IsSelfAdjoint P := hP.1
  rw [sqrt_eq_cfc_real hP, pinvSqrt, supportProj_eq_cfc hP,
    ← cfc_mul _ _ P (continuousOn_spectrum P _) (continuousOn_spectrum P _)]
  refine cfc_congr fun t ht => ?_
  have h0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP.nonneg ht
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · rw [if_neg h.ne', Real.sqrt_eq_rpow, ← Real.rpow_add h]; norm_num

/-- `P^{-1/2} P^{1/2} = Π_P`. -/
theorem pinvSqrt_mul_sqrt {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    pinvSqrt P * CFC.sqrt P = supportProj P := by
  have h := congrArg conjTranspose (sqrt_mul_pinvSqrt hP)
  have h1 : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg P).posSemidef.1
  rwa [conjTranspose_mul, h1, pinvSqrt_conjTranspose, supportProj_conjTranspose hP] at h

/-- `P^{1/2} (1 - Π_P) = 0`. -/
theorem sqrt_mul_one_sub_supportProj {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    CFC.sqrt P * (1 - supportProj P) = 0 := by
  have hsa : IsSelfAdjoint P := hP.1
  rw [mul_sub, mul_one, sqrt_eq_cfc_real hP, supportProj_eq_cfc hP,
    ← cfc_mul _ _ P (continuousOn_spectrum P _) (continuousOn_spectrum P _), sub_eq_zero]
  refine cfc_congr fun t _ => ?_
  by_cases h : t = 0 <;> simp [h]

/-- `(1 - Π_P) P^{1/2} = 0`. -/
theorem one_sub_supportProj_mul_sqrt {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    (1 - supportProj P) * CFC.sqrt P = 0 := by
  have h := congrArg conjTranspose (sqrt_mul_one_sub_supportProj hP)
  have h1 : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg P).posSemidef.1
  rwa [conjTranspose_mul, h1, conjTranspose_sub, conjTranspose_one,
    supportProj_conjTranspose hP, conjTranspose_zero] at h

theorem ext_of_mulVec_eq {M N : Matrix κ κ ℂ} (h : ∀ w, M *ᵥ w = N *ᵥ w) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- If `0 ≤ M ≤ P` then `M (1 - Π_P) = 0`: `M` vanishes off the support of `P`. -/
theorem mul_one_sub_supportProj {P M : Matrix κ κ ℂ} (hP : P.PosSemidef) (hM : M.PosSemidef)
    (hle : M ≤ P) : M * (1 - supportProj P) = 0 := by
  refine ext_of_mulVec_eq fun w => ?_
  rw [zero_mulVec, ← mulVec_mulVec]
  set u := (1 - supportProj P) *ᵥ w
  have hPu : P *ᵥ u = 0 := by
    simp only [u, mulVec_mulVec, mul_sub, mul_one, mul_supportProj hP, sub_self, zero_mulVec]
  have h1 := (Matrix.le_iff.1 hle).dotProduct_mulVec_nonneg u
  rw [sub_mulVec, hPu, zero_sub, dotProduct_neg] at h1
  have h2 := hM.dotProduct_mulVec_nonneg u
  have h3 : star u ⬝ᵥ M *ᵥ u = 0 := le_antisymm (neg_nonneg.1 h1) h2
  exact (hM.dotProduct_mulVec_zero_iff u).1 h3

/-- If `0 ≤ M ≤ P` then `Π_P M Π_P = M`. -/
theorem supportProj_conj_eq {P M : Matrix κ κ ℂ} (hP : P.PosSemidef) (hM : M.PosSemidef)
    (hle : M ≤ P) : supportProj P * M * supportProj P = M := by
  have h := mul_one_sub_supportProj hP hM hle
  rw [mul_sub, mul_one, sub_eq_zero] at h
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, hM.1.eq, supportProj_conjTranspose hP] at h'
  rw [← h', ← h]

/-- If `0 ≤ M ≤ P` then `P^{1/2} (P^{-1/2} M P^{-1/2}) P^{1/2} = M`. -/
theorem sqrt_conj_pinvSqrt_conj {P M : Matrix κ κ ℂ} (hP : P.PosSemidef) (hM : M.PosSemidef)
    (hle : M ≤ P) : CFC.sqrt P * (pinvSqrt P * M * pinvSqrt P) * CFC.sqrt P = M := by
  have : CFC.sqrt P * (pinvSqrt P * M * pinvSqrt P) * CFC.sqrt P =
      (CFC.sqrt P * pinvSqrt P) * M * (pinvSqrt P * CFC.sqrt P) := by noncomm_ring
  rw [this, sqrt_mul_pinvSqrt hP, pinvSqrt_mul_sqrt hP, supportProj_conj_eq hP hM hle]

end Proj

/-! ### Expectations in the states `Φ̃` -/

section Expect

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- `⟨c v| M |c v⟩ = |c|² ⟨v| M |v⟩`. -/
theorem expect_smul (c : ℂ) (v : ιA × ιB → ℂ) (M : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    expect (c • v) M = Complex.normSq c * expect v M := by
  have key : star c * c = (Complex.normSq c : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  simp only [expect, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [show ∀ x : ℂ, c * (star c * x) = (Complex.normSq c : ℂ) * x from
    fun x => by rw [← mul_assoc, mul_comm c, key], Complex.re_ofReal_mul]

/-- `⟨K v| M |K v⟩ = ⟨v| K† M K |v⟩`. -/
theorem expect_mulVec (K : Matrix (ιA × ιB) (ιA × ιB) ℂ) (v : ιA × ιB → ℂ)
    (M : Matrix (ιA × ιB) (ιA × ιB) ℂ) : expect (K *ᵥ v) M = expect v (Kᴴ * M * K) := by
  simp only [expect, Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-- `⟨Φ| M ⊗ N |Φ⟩ = ⟨ψ| P^{1/2} M P^{1/2} ⊗ Q^{1/2} N Q^{1/2} |ψ⟩` for `Φ = Φ(P, Q, ψ)`. -/
theorem expect_phiState (P : Matrix ιA ιA ℂ) (Q : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ)
    (M : Matrix ιA ιA ℂ) (N : Matrix ιB ιB ℂ) :
    expect (phiState P Q ψ) (M ⊗ₖ N) =
      expect ψ ((CFC.sqrt P * M * CFC.sqrt P) ⊗ₖ (CFC.sqrt Q * N * CFC.sqrt Q)) := by
  have h1 : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg P).posSemidef.1
  have h2 : (CFC.sqrt Q)ᴴ = CFC.sqrt Q := (CFC.sqrt_nonneg Q).posSemidef.1
  rw [phiState, expect_mulVec, conjTranspose_kronecker, h1, h2, ← mul_kronecker_mul,
    ← mul_kronecker_mul]

/-- `⟨Φ̃| M ⊗ N |Φ̃⟩ = γ⁻² ⟨Φ| M ⊗ N |Φ⟩` (both sides `0` if `γ = 0`). -/
theorem expect_phiTilde (P : Matrix ιA ιA ℂ) (Q : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ)
    (M : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    expect (phiTilde P Q ψ) M = (gammaN P Q ψ)⁻¹ ^ 2 * expect (phiState P Q ψ) M := by
  rw [phiTilde, expect_smul]
  congr 1
  rw [← Complex.ofReal_inv, Complex.normSq_ofReal, sq]

/-- BVY line 1610 (the computation behind the main lemma's claim): for `0 ≤ M ≤ P`,
`0 ≤ N ≤ Q`, `⟨Φ̃| P^{-1/2} M P^{-1/2} ⊗ Q^{-1/2} N Q^{-1/2} |Φ̃⟩ = γ⁻² ⟨ψ| M ⊗ N |ψ⟩`. -/
theorem expect_phiTilde_pinv {P M : Matrix ιA ιA ℂ} {Q N : Matrix ιB ιB ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hMP : M ≤ P) (hNQ : N ≤ Q) (ψ : ιA × ιB → ℂ) :
    expect (phiTilde P Q ψ) ((pinvSqrt P * M * pinvSqrt P) ⊗ₖ (pinvSqrt Q * N * pinvSqrt Q)) =
      (gammaN P Q ψ)⁻¹ ^ 2 * expect ψ (M ⊗ₖ N) := by
  rw [expect_phiTilde, expect_phiState, sqrt_conj_pinvSqrt_conj hP hM hMP,
    sqrt_conj_pinvSqrt_conj hQ hN hNQ]

/-- The part of Alice's operator off the support of `P` is invisible in `Φ̃(P, Q, ψ)`. -/
theorem expect_phiTilde_compl_left {P : Matrix ιA ιA ℂ} (hP : P.PosSemidef)
    (Q : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) (N : Matrix ιB ιB ℂ) :
    expect (phiTilde P Q ψ) ((1 - supportProj P) ⊗ₖ N) = 0 := by
  rw [expect_phiTilde, expect_phiState, mul_assoc, one_sub_supportProj_mul_sqrt hP]
  simp [expect]

/-- The part of Bob's operator off the support of `Q` is invisible in `Φ̃(P, Q, ψ)`. -/
theorem expect_phiTilde_compl_right (P : Matrix ιA ιA ℂ) {Q : Matrix ιB ιB ℂ}
    (hQ : Q.PosSemidef) (ψ : ιA × ιB → ℂ) (M : Matrix ιA ιA ℂ) :
    expect (phiTilde P Q ψ) (M ⊗ₖ (1 - supportProj Q)) = 0 := by
  rw [expect_phiTilde, expect_phiState, mul_assoc (CFC.sqrt Q),
    one_sub_supportProj_mul_sqrt hQ]
  simp [expect]

end Expect

end L51

end BVY4

end MIPStar
