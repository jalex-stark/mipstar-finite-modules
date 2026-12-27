import LeanMipstar.ParRep.Section4Statements

/-!
# Shared facts for the proofs of BVY Sections 4–5

Basic, fully proved facts about the objects of `Section4Statements.lean`, shared by the proofs
of `lem:unitary_bounds`, `lem:norms-are-close`, `prop:local_unitaries` and the main lemma.

* `vnorm`: it is the Euclidean norm (`vnorm_eq_norm`), hence nonnegative, definite, homogeneous,
  subadditive; `vnorm_sq` relates it to `⟨v, v⟩` (which is `vnsq`); it is invariant under
  unitaries and under `U ⊗ₖ V` for unitaries `U`, `V`.
* `Φ = γ Φ̃` and `‖Φ̃‖ = 1` when `γ ≠ 0`; `gam² = condH`, `gamBx² = condH` (`gamma_def_1/3`).
* `avgI`: monotone, linear, constants, Jensen for `√`, and the Markov step from an average bound to
  the "number of bad `i` is at most `K t m`" form used in the statements.
* `lawR`, `lawRbot`: nonnegative, summing to `1`, and `𝔼_I ‖P_{R|⊥,⊥,W_C} - P_{R|W_C}‖ ≤ 6√δ/α²`
  (from `real_skew_3`).
* `hatA`, `hatB`: positive semidefinite. (That `∑_{a_i} Â(a_i)` is the support projection of
  `A_{ω_{-i},x}(a_C)` is not proved here.)
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

open SkewReal BVYStates GammaReal Skew.SkewSetup

/-! ### The Euclidean norm `vnorm` -/

section VNorm

variable {ι : Type*} [Fintype ι]

/-- `Re ⟨v, v⟩ = ∑ |v_i|²`. -/
theorem re_dot_self (v : ι → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- `vnorm` is the norm of `EuclideanSpace ℂ ι`. -/
theorem vnorm_eq_norm (v : ι → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq, vnorm, re_dot_self]

theorem vnorm_nonneg (v : ι → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

/-- `‖v‖² = Re ⟨v, v⟩`. -/
theorem vnorm_sq (v : ι → ℂ) : vnorm v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vnorm, Real.sq_sqrt]
  rw [re_dot_self]; positivity

/-- `⟨v, v⟩ = ‖v‖²` as complex numbers. -/
theorem dot_self_eq (v : ι → ℂ) : star v ⬝ᵥ v = ((vnorm v ^ 2 : ℝ) : ℂ) := by
  rw [vnorm_sq]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im, dotProduct, Pi.star_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Complex.mul_im]; ring

theorem vnorm_zero : vnorm (0 : ι → ℂ) = 0 := by simp [vnorm]

theorem vnorm_eq_zero {v : ι → ℂ} : vnorm v = 0 ↔ v = 0 := by
  rw [vnorm_eq_norm, norm_eq_zero]
  constructor
  · intro h; simpa using congrArg WithLp.ofLp h
  · rintro rfl; rfl

theorem vnorm_smul (c : ℂ) (v : ι → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  rw [vnorm_eq_norm, vnorm_eq_norm, WithLp.toLp_smul, norm_smul]

theorem vnorm_neg (v : ι → ℂ) : vnorm (-v) = vnorm v := by
  rw [vnorm_eq_norm, vnorm_eq_norm, WithLp.toLp_neg, norm_neg]

theorem vnorm_add_le (u v : ι → ℂ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  rw [vnorm_eq_norm, vnorm_eq_norm, vnorm_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

theorem vnorm_sub_comm (u v : ι → ℂ) : vnorm (u - v) = vnorm (v - u) := by
  rw [← neg_sub, vnorm_neg]

/-- The triangle inequality in the form used for chains of approximations. -/
theorem vnorm_sub_le (u v w : ι → ℂ) : vnorm (u - w) ≤ vnorm (u - v) + vnorm (v - w) := by
  have : u - w = (u - v) + (v - w) := by abel
  rw [this]; exact vnorm_add_le _ _

theorem vnorm_sub_le' (u v : ι → ℂ) : vnorm (u - v) ≤ vnorm u + vnorm v := by
  rw [sub_eq_add_neg, ← vnorm_neg v]; exact vnorm_add_le _ _

variable [DecidableEq ι]

/-- A unitary preserves `vnorm`. -/
theorem vnorm_unitary {W : Matrix ι ι ℂ} (hW : W ∈ unitary (Matrix ι ι ℂ)) (v : ι → ℂ) :
    vnorm (W *ᵥ v) = vnorm v := by
  rw [vnorm, vnorm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem hW, one_mulVec]

/-- `U ⊗ₖ V` preserves `vnorm` for unitaries `U`, `V`. -/
theorem vnorm_kron_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) (v : ι × κ → ℂ) :
    vnorm (((U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ)) *ᵥ v) = vnorm v :=
  vnorm_unitary (kronecker_mem_unitary U.2 V.2) v

/-- `U ⊗ₖ 1` preserves `vnorm` for a unitary `U`. -/
theorem vnorm_kron_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (v : ι × κ → ℂ) :
    vnorm (((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v) = vnorm v :=
  vnorm_kron_unitary U 1 v

/-- `1 ⊗ₖ V` preserves `vnorm` for a unitary `V`. -/
theorem vnorm_one_kron {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix.unitaryGroup κ ℂ) (v : ι × κ → ℂ) :
    vnorm (((1 : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ)) *ᵥ v) = vnorm v :=
  vnorm_kron_unitary 1 V v

end VNorm

/-! ### `Φ`, `γ`, `Φ̃` -/

section Phi

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ)

/-- `γ = ‖Φ‖`. -/
theorem vnorm_phiState : vnorm (phiState S T ψ) = gammaN S T ψ := rfl

theorem gammaN_nonneg : 0 ≤ gammaN S T ψ := Real.sqrt_nonneg _

/-- `Φ = γ Φ̃` when `γ ≠ 0` (line 870s). -/
theorem phiState_eq_smul (h : gammaN S T ψ ≠ 0) :
    phiState S T ψ = ((gammaN S T ψ : ℝ) : ℂ) • phiTilde S T ψ := by
  rw [phiTilde, smul_smul, mul_inv_cancel₀ (by exact_mod_cast h), one_smul]

/-- `‖Φ̃‖ = 1` when `γ ≠ 0`. -/
theorem vnorm_phiTilde (h : gammaN S T ψ ≠ 0) : vnorm (phiTilde S T ψ) = 1 := by
  rw [phiTilde, vnorm_smul, vnorm_phiState, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (gammaN_nonneg S T ψ), inv_mul_cancel₀ h]

end Phi

/-! ### `𝔼_I` -/

section AvgI

variable {n : ℕ} (C : Finset (Fin n))

theorem avgI_def (f : COut C → ℝ) :
    avgI C f = (1 / ((n - C.card : ℕ) : ℝ)) * ∑ i, f i := rfl

theorem avgI_mono {f g : COut C → ℝ} (h : ∀ i, f i ≤ g i) : avgI C f ≤ avgI C g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avgI_nonneg {f : COut C → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avgI C f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => h i)

theorem avgI_add (f g : COut C → ℝ) : avgI C (fun i => f i + g i) = avgI C f + avgI C g := by
  simp only [avgI, Finset.sum_add_distrib, mul_add]

theorem avgI_const_mul (c : ℝ) (f : COut C → ℝ) : avgI C (fun i => c * f i) = c * avgI C f := by
  simp only [avgI, ← Finset.mul_sum]; ring

theorem avgI_const (hm : C.card < n) (c : ℝ) : avgI C (fun _ => c) = c := by
  have hm' : ((n - C.card : ℕ) : ℝ) ≠ 0 := by
    have := Nat.sub_pos_of_lt hm; positivity
  simp only [avgI, Finset.sum_const, Finset.card_univ, card_COut, nsmul_eq_mul]
  field_simp

/-- `m · 𝔼_I f = ∑_{i ∉ C} f i` (`m = n - |C| > 0`). -/
theorem mul_avgI (hm : C.card < n) (f : COut C → ℝ) :
    ((n - C.card : ℕ) : ℝ) * avgI C f = ∑ i, f i := by
  have hm' : ((n - C.card : ℕ) : ℝ) ≠ 0 := by
    have := Nat.sub_pos_of_lt hm; positivity
  simp only [avgI]; field_simp

/-- Jensen for `√`: `𝔼_I √f ≤ √(𝔼_I f)`. -/
theorem avgI_sqrt_le {f : COut C → ℝ} (hf : ∀ i, 0 ≤ f i) :
    avgI C (fun i => √(f i)) ≤ √(avgI C f) := by
  have hcs : (∑ i, √(f i)) ^ 2 ≤ ((n - C.card : ℕ) : ℝ) * ∑ i, f i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : COut C => (1 : ℝ))
      (fun i => √(f i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, card_COut,
      nsmul_eq_mul, mul_one, Real.sq_sqrt (hf _)] at h
    exact h
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  simp only [avgI, mul_pow]
  rcases Nat.eq_zero_or_pos (n - C.card) with h0 | hpos
  · simp [h0]
  · have hm : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by exact_mod_cast hpos
    calc (1 / ((n - C.card : ℕ) : ℝ)) ^ 2 * (∑ i, √(f i)) ^ 2
        ≤ (1 / ((n - C.card : ℕ) : ℝ)) ^ 2 * (((n - C.card : ℕ) : ℝ) * ∑ i, f i) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 1 / ((n - C.card : ℕ) : ℝ) * ∑ i, f i := by field_simp

/-- Markov: if `𝔼_I f ≤ T` with `f ≥ 0`, then `#{i ∉ C | f i > s} ≤ (T / s) · m`. This is the
step from an average bound to the "with probability `≥ 1 - K t` over `i`" form. -/
theorem card_bad_le (hm : C.card < n) {f : COut C → ℝ} (hf : ∀ i, 0 ≤ f i) {s T : ℝ}
    (hs : 0 < s) (hT : avgI C f ≤ T) :
    ((Finset.univ.filter fun i => ¬ f i ≤ s).card : ℝ) ≤ T / s * ((n - C.card : ℕ) : ℝ) := by
  have hm' : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hsum : ∑ i, f i ≤ ((n - C.card : ℕ) : ℝ) * T := by
    rw [← mul_avgI C hm]; exact mul_le_mul_of_nonneg_left hT hm'.le
  have hbad : ((Finset.univ.filter fun i => ¬ f i ≤ s).card : ℝ) * s ≤ ∑ i, f i := by
    calc ((Finset.univ.filter fun i => ¬ f i ≤ s).card : ℝ) * s
        = ∑ i ∈ Finset.univ.filter (fun i => ¬ f i ≤ s), s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ f i ≤ s), f i :=
          Finset.sum_le_sum fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le
      _ ≤ ∑ i, f i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hf i
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith

end AvgI

/-! ### Laws of `R_{-i}` at the level of a `SkewSetup` -/

section SkewLaws

variable {ι O Q T0 V : Type*} [Fintype ι] [Fintype O] [Fintype Q] [Fintype T0] [Fintype V]
  [DecidableEq ι] [DecidableEq O] [DecidableEq Q] [DecidableEq T0] [DecidableEq V]
  {S : Skew.SkewSetup ι O Q T0 V}

/-- `lem:data-processing` for the second marginal. -/
theorem tvDist_marginalSnd_le {F G : Type*} [Fintype F] [Fintype G] (P R : F × G → ℝ) :
    tvDist (fun g => ∑ f, P (f, g)) (fun g => ∑ f, R (f, g)) ≤ tvDist P R := by
  simp only [tvDist, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm]
  gcongr with g
  exact Finset.abs_sum_le_sum_abs _ _

/-- Summing `Qᵢ` out of `P_{Ωᵢ Qᵢ R_{-i} | W}` gives `P_{Ωᵢ R_{-i} | W}`. -/
theorem sum_q_lawOQR (i : ι) (o : O) (r : Rm ι O T0 V i) :
    ∑ q, S.lawOQR i ((o, q), r) = S.hol.QTV (ins i o r) := by
  simp only [Skew.SkewSetup.lawOQR, HolSetup.QTVU]
  exact sum_marginal (fun u => S.hol.Q (ins i o r).1 u (ins i o r).2) i

/-- `P_{Ωᵢ R_{-i} | W}` sums to one. -/
theorem sum_ins_QTV (hW : 0 < S.pW) (i : ι) :
    ∑ o, ∑ r, S.hol.QTV (ins i o r) = 1 := by
  rw [← Skew.SkewSetup.sum_ins i (fun s => S.hol.QTV s)]
  exact HolSetup.sum_QTV hW

/-- `P_{Ωᵢ | W}` sums to one. -/
theorem sum_lawO (hW : 0 < S.pW) (i : ι) : ∑ o, S.lawO i o = 1 := sum_ins_QTV hW i

/-- `P_{R_{-i} | Qᵢ = q, W}` sums to one when `P(Qᵢ = q | W) ≠ 0`. -/
theorem sum_condRQ (i : ι) (q : Q) (hq : S.lawQ i q ≠ 0) : ∑ r, S.condRQ i q r = 1 := by
  simp only [Skew.SkewSetup.condRQ, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hq, Skew.SkewSetup.lawQ, Finset.sum_comm]

/-- Marginalising `real_skew_3`: `‖P_{R|q} - ∑_o P_{Ωᵢ R_{-i}}‖ ≤ ‖P_Ω P_{R|q} - P_Ω P_{R|Ω}‖`. -/
theorem tvDist_condRQ_le (hW : 0 < S.pW) (i : ι) (q : Q) :
    tvDist (S.condRQ i q) (fun r => ∑ o, S.hol.QTV (ins i o r)) ≤
      tvDist (jointOf (S.lawO i) fun _ => S.condRQ i q) (jointOf (S.lawO i) (S.condRO i)) := by
  have h1 : S.condRQ i q = fun r => ∑ o, jointOf (S.lawO i) (fun _ => S.condRQ i q) (o, r) := by
    funext r; simp only [jointOf, ← Finset.sum_mul, sum_lawO hW i, one_mul]
  have h2 : (fun r => ∑ o, S.hol.QTV (ins i o r)) =
      fun r => ∑ o, jointOf (S.lawO i) (S.condRO i) (o, r) := by
    funext r; simp only [jointOf, Skew.SkewSetup.lawO_mul_condRO hW]
  calc _ = _ := by rw [h2]; exact congrArg (tvDist · _) h1
    _ ≤ _ := tvDist_marginalSnd_le (jointOf (S.lawO i) fun _ => S.condRQ i q)
        (jointOf (S.lawO i) (S.condRO i))

end SkewLaws

/-! ### `lawR`, `lawRbot`, and the bound from `real_skew_3` -/

section Laws

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))
  (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- `P_{R_{-i} | W_C}(r) = ∑_{ω_i} P_{Ωᵢ R_{-i} | W_C}(ω_i, r)`. -/
theorem lawR_eq (i : COut C) (r : RR C X Y A B i) :
    lawR G α x₀ y₀ C hG hα0 hα1 St i r =
      ∑ o, (realSetup C hG hα0 hα1 St.corr_isProb).hol.QTV (ins i o r) := by
  simp only [lawR]; exact Finset.sum_congr rfl fun o _ => sum_q_lawOQR i o r

variable {G α x₀ y₀ C hG hα0 hα1 St}

/-- `P_{R_{-i} | W_C} ≥ 0`. -/
theorem lawR_nonneg (hW : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C) (r : RR C X Y A B i) :
    0 ≤ lawR G α x₀ y₀ C hG hα0 hα1 St i r := by
  rw [← pW_eq_probWC C hG hα0 hα1 St.corr_isProb] at hW
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Skew.SkewSetup.lawOQR_nonneg hW i _

/-- `P_{R_{-i} | W_C}` sums to one. -/
theorem sum_lawR (hW : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C) :
    ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r = 1 := by
  rw [← pW_eq_probWC C hG hα0 hα1 St.corr_isProb] at hW
  simp only [lawR_eq]
  rw [Finset.sum_comm]
  exact sum_ins_QTV hW i

/-- `P_{R_{-i} | ⊥⊥, W_C} ≥ 0`. -/
theorem lawRbot_nonneg (hW : 0 < probWC C G α x₀ y₀ St.corr) (i : COut C)
    (r : RR C X Y A B i) : 0 ≤ lawRbot G α x₀ y₀ C hG hα0 hα1 St i r := by
  rw [← pW_eq_probWC C hG hα0 hα1 St.corr_isProb] at hW
  exact Skew.SkewSetup.condRQ_nonneg hW i _ _

/-- `P_{R_{-i} | ⊥⊥, W_C}` sums to one when `P(X_i Y_i = ⊥⊥ | W_C) ≠ 0`. (If that probability
is `0` the conditional law is the zero function by convention.) -/
theorem sum_lawRbot (i : COut C)
    (hq : (realSetup C hG hα0 hα1 St.corr_isProb).lawQ i (x₀, y₀) ≠ 0) :
    ∑ r, lawRbot G α x₀ y₀ C hG hα0 hα1 St i r = 1 :=
  sum_condRQ i _ hq

/-- From `real_skew_3` (`lem:real_skew`, item 3) by marginalising out `Ω_i`:
`𝔼_I ‖P_{R_{-i} | ⊥⊥, W_C} - P_{R_{-i} | W_C}‖ ≤ 6 √δ / α²` (line 1081). -/
theorem avgI_tvDist_lawRbot_lawR (hm : C.card < n) (hW : 0 < probWC C G α x₀ y₀ St.corr) :
    avgI C (fun i => tvDist (lawRbot G α x₀ y₀ C hG hα0 hα1 St i)
      (lawR G α x₀ y₀ C hG hα0 hα1 St i)) ≤
      6 * √(deltaC C G α x₀ y₀ St.corr) / α ^ 2 := by
  refine le_trans ?_ (real_skew_3 C hG hα0 hα1 St.corr_isProb hm hW)
  have hW' := hW
  rw [← pW_eq_probWC C hG hα0 hα1 St.corr_isProb] at hW'
  refine avgI_mono C fun i => ?_
  have h : lawR G α x₀ y₀ C hG hα0 hα1 St i = fun r => ∑ o,
      (realSetup C hG hα0 hα1 St.corr_isProb).hol.QTV (ins i o r) := by
    funext r; exact lawR_eq G α x₀ y₀ C hG hα0 hα1 St i r
  rw [h]
  exact tvDist_condRQ_le hW' i (x₀, y₀)

end Laws

/-! ### `γ² = P(a_C b_C | …)` -/

section Gamma

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y} {n : ℕ} {C : Finset (Fin n)}

/-- `eq:gamma-def-1` for `gam`: `γ_{r,s,y}² = P(a_C b_C | ω_{-i}, X_i = s, Y_i = y)`. -/
theorem gam_sq (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB) {i : COut C}
    (r : RR C X Y A B i) (s : X) (y : Y)
    (htot : ∑ v, jointH G α x₀ y₀ C St.corr i.1 (oFull x₀ C r) (hXY s y) v ≠ 0) :
    gam G α x₀ y₀ C St r s y ^ 2 =
      condH G α x₀ y₀ C St.corr i.1 (oFull x₀ C r) (hXY s y) r.2.2 :=
  gamma_def_1 (C := C) (i := i.1) (o := oFull x₀ C r) hG hα0 hα1 St s y htot r.2.2

/-- `eq:gamma-def-3` for `gamBx`: `γ_{r,⊥/m,y}² = P(a_C b_C | ω_{-i}, Ω_i = (A, m), Y_i = y)`. -/
theorem gamBx_sq (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB) {i : COut C}
    (r : RR C X Y A B i) (m : X) (y : Y)
    (htot : ∑ v, jointH G α x₀ y₀ C St.corr i.1 (oFull x₀ C r) (hMY m y) v ≠ 0) :
    gamBx G α x₀ y₀ C St r m y ^ 2 =
      condH G α x₀ y₀ C St.corr i.1 (oFull x₀ C r) (hMY m y) r.2.2 :=
  gamma_def_3 (C := C) (i := i.1) (o := oFull x₀ C r) hG hα0 hα1 St m y htot r.2.2

end Gamma

/-! ### `Â`, `B̂` are positive semidefinite -/

section Hat

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  {n : ℕ} {C : Finset (Fin n)}

/-- `P^{-1/2}` (via `cfc`) is self-adjoint. -/
theorem pinvSqrt_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℂ) :
    (pinvSqrt P)ᴴ = pinvSqrt P := by
  have h : IsSelfAdjoint (pinvSqrt P) := cfc_predicate _ _
  rw [← star_eq_conjTranspose]; exact h

/-- `P^{-1/2} M P^{-1/2}` is positive semidefinite when `M` is. -/
theorem posSemidef_pinvSqrt_conj {κ : Type*} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℂ)
    {M : Matrix κ κ ℂ} (hM : M.PosSemidef) : (pinvSqrt P * M * pinvSqrt P).PosSemidef := by
  have := hM.conjTranspose_mul_mul_same (pinvSqrt P)
  rwa [pinvSqrt_conjTranspose] at this

/-- Main lemma, line 1610: `Â_{r,x}(a_i) ⪰ 0`. -/
theorem hatA_posSemidef (G : Game X Y A B) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x₀ : X)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB) {i : COut C}
    (r : RR C X Y A B i) (x : X) (ai : A) : (hatA G α x₀ C St r x ai).PosSemidef :=
  Matrix.posSemidef_sum _ fun a _ => posSemidef_pinvSqrt_conj _ <|
    avgOp_posSemidef _ (pX_nonneg i.1 _ hα0 hα1 x) _ fun x' => (St.alice x').posSemidef a

/-- Main lemma, line 1610: `B̂_{r,y}(b_i) ⪰ 0`. -/
theorem hatB_posSemidef (G : Game X Y A B) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x₀ : X)
    (y₀ : Y) (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    {i : COut C} (r : RR C X Y A B i) (y : Y) (bi : B) :
    (hatB G α x₀ y₀ C St r y bi).PosSemidef :=
  Matrix.posSemidef_sum _ fun b _ => posSemidef_pinvSqrt_conj _ <|
    avgOp_posSemidef _ (qY_nonneg i.1 _ hα0 hα1 y) _ fun y' => (St.bob y').posSemidef b

end Hat

end BVY4

end MIPStar
