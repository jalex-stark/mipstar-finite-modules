import LeanMipstar.ParRep.L51Law

/-!
# The quantum step of BVY `lem:anchorpr_main_lemma` (lines 1648–1703)

The paper bounds `‖P_{R|W_C} P_{XY} Q_{AB|r,x,y} - P_{R|W_C} P_{XY} P_{AB|r,x,y}‖` by
`𝔼 ‖(U ⊗ V) Φ̃_{r,⊥,⊥} - Φ̃_{r,x,y}‖`: two states that are close give close outcome laws for
the same measurement. Here:

* `l51_sum_abs_expect_sub_le`: for PSD `M_k` with `∑ M_k ≤ 1` and `‖u‖, ‖v‖ ≤ 1`,
  `∑_k |⟨u|M_k|u⟩ - ⟨v|M_k|v⟩| ≤ 2 ‖u - v‖`;
* `l51_sum_abs_qLaw_sub_pCond_le`: its instance with `M_{a,b} = Â_{r,x}(a) ⊗ B̂_{r,y}(b)`,
  `u = (U ⊗ V) Φ̃_{r,⊥,⊥}`, `v = Φ̃_{r,x,y}`.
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

section QB

variable {κ ι' : Type*} [Fintype κ] [Fintype ι'] [DecidableEq ι']

/-- Cauchy–Schwarz: `‖⟨a, b⟩‖ ≤ ‖a‖ ‖b‖`. -/
theorem l51_norm_dot_le (a b : ι' → ℂ) : ‖star a ⬝ᵥ b‖ ≤ vnorm a * vnorm b := by
  rw [vnorm_eq_norm, vnorm_eq_norm]
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ ι')
    (WithLp.toLp 2 b)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

/-- `Re ⟨p|M|p⟩ ≥ 0` for PSD `M`. -/
theorem l51_re_nonneg {M : Matrix ι' ι' ℂ} (hM : M.PosSemidef) (p : ι' → ℂ) :
    0 ≤ (star p ⬝ᵥ M *ᵥ p).re :=
  (Complex.le_def.1 (hM.dotProduct_mulVec_nonneg p)).1

/-- Cauchy–Schwarz for a PSD form: `‖⟨a|M|b⟩‖ ≤ √⟨a|M|a⟩ √⟨b|M|b⟩`. -/
theorem l51_norm_form_le {M : Matrix ι' ι' ℂ} (hM : M.PosSemidef) (a b : ι' → ℂ) :
    ‖star a ⬝ᵥ M *ᵥ b‖ ≤ √((star a ⬝ᵥ M *ᵥ a).re) * √((star b ⬝ᵥ M *ᵥ b).re) := by
  obtain ⟨N, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have key : ∀ p q : ι' → ℂ, star p ⬝ᵥ (star N * N) *ᵥ q = star (N *ᵥ p) ⬝ᵥ (N *ᵥ q) := by
    intro p q
    rw [star_eq_conjTranspose, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  rw [key, key, key]
  exact l51_norm_dot_le _ _

/-- `∑_k Re ⟨w|M_k|w⟩ ≤ ‖w‖²` when `∑_k M_k ≤ 1`. -/
theorem l51_sum_re_le (M : κ → Matrix ι' ι' ℂ) (hs : ∑ k, M k ≤ 1) (w : ι' → ℂ) :
    ∑ k, (star w ⬝ᵥ M k *ᵥ w).re ≤ (star w ⬝ᵥ w).re := by
  have h := l51_re_nonneg (Matrix.le_iff.1 hs) w
  simp only [sub_mulVec, one_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum,
    Complex.sub_re, Complex.re_sum] at h
  linarith

/-- `√(∑_k Re ⟨w|M_k|w⟩) ≤ ‖w‖` when `∑_k M_k ≤ 1`. -/
theorem l51_sqrt_sum_re_le (M : κ → Matrix ι' ι' ℂ) (hs : ∑ k, M k ≤ 1) (w : ι' → ℂ) :
    √(∑ k, (star w ⬝ᵥ M k *ᵥ w).re) ≤ vnorm w :=
  Real.sqrt_le_sqrt (l51_sum_re_le M hs w)

/-- `∑_k ‖⟨a|M_k|b⟩‖ ≤ ‖a‖ ‖b‖` for PSD `M_k` with `∑_k M_k ≤ 1`. -/
theorem l51_sum_norm_form_le (M : κ → Matrix ι' ι' ℂ) (hM : ∀ k, (M k).PosSemidef)
    (hs : ∑ k, M k ≤ 1) (a b : ι' → ℂ) :
    ∑ k, ‖star a ⬝ᵥ M k *ᵥ b‖ ≤ vnorm a * vnorm b := by
  calc ∑ k, ‖star a ⬝ᵥ M k *ᵥ b‖
      ≤ ∑ k, √((star a ⬝ᵥ M k *ᵥ a).re) * √((star b ⬝ᵥ M k *ᵥ b).re) :=
        Finset.sum_le_sum fun k _ => l51_norm_form_le (hM k) a b
    _ ≤ √(∑ k, (star a ⬝ᵥ M k *ᵥ a).re) * √(∑ k, (star b ⬝ᵥ M k *ᵥ b).re) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun k => l51_re_nonneg (hM k) a)
          (fun k => l51_re_nonneg (hM k) b)
    _ ≤ vnorm a * vnorm b :=
        mul_le_mul (l51_sqrt_sum_re_le M hs a) (l51_sqrt_sum_re_le M hs b)
          (Real.sqrt_nonneg _) (vnorm_nonneg a)

/-- The quantum step of `lem:anchorpr_main_lemma` (lines 1648–1703): for PSD `M_k` with
`∑ M_k ≤ 1` and `‖u‖, ‖v‖ ≤ 1`, `∑_k |⟨u|M_k|u⟩ - ⟨v|M_k|v⟩| ≤ 2 ‖u - v‖`. -/
theorem l51_sum_abs_expect_sub_le (M : κ → Matrix ι' ι' ℂ) (hM : ∀ k, (M k).PosSemidef)
    (hs : ∑ k, M k ≤ 1) (u v : ι' → ℂ) (hu : vnorm u ≤ 1) (hv : vnorm v ≤ 1) :
    ∑ k, |(star u ⬝ᵥ M k *ᵥ u).re - (star v ⬝ᵥ M k *ᵥ v).re| ≤ 2 * vnorm (u - v) := by
  have hdec : ∀ k, (star u ⬝ᵥ M k *ᵥ u) - (star v ⬝ᵥ M k *ᵥ v) =
      star (u - v) ⬝ᵥ M k *ᵥ u + star v ⬝ᵥ M k *ᵥ (u - v) := by
    intro k
    simp only [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
    ring
  have hk : ∀ k, |(star u ⬝ᵥ M k *ᵥ u).re - (star v ⬝ᵥ M k *ᵥ v).re| ≤
      ‖star (u - v) ⬝ᵥ M k *ᵥ u‖ + ‖star v ⬝ᵥ M k *ᵥ (u - v)‖ := by
    intro k
    rw [← Complex.sub_re, hdec]
    exact (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
  have h1 := l51_sum_norm_form_le M hM hs (u - v) u
  have h2 := l51_sum_norm_form_le M hM hs v (u - v)
  have hw := vnorm_nonneg (u - v)
  calc _ ≤ ∑ k, (‖star (u - v) ⬝ᵥ M k *ᵥ u‖ + ‖star v ⬝ᵥ M k *ᵥ (u - v)‖) :=
        Finset.sum_le_sum fun k _ => hk k
    _ ≤ vnorm (u - v) * vnorm u + vnorm v * vnorm (u - v) := by
        rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
    _ ≤ 2 * vnorm (u - v) := by nlinarith

end QB

/-- `P ⊗ Q ≤ 1` for `0 ≤ P ≤ 1`, `0 ≤ Q ≤ 1`. -/
theorem l51_kron_le_one {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {P : Matrix ιA ιA ℂ} {Q : Matrix ιB ιB ℂ} (hP0 : P.PosSemidef)
    (hP1 : P ≤ 1) (hQ1 : Q ≤ 1) : P ⊗ₖ Q ≤ 1 := by
  rw [Matrix.le_iff]
  have he : (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) - P ⊗ₖ Q =
      (1 - P) ⊗ₖ (1 : Matrix ιB ιB ℂ) + P ⊗ₖ (1 - Q) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [sub_apply, add_apply, kronecker_apply, one_apply, Prod.mk.injEq]
    by_cases ha : a = c <;> by_cases hb : b = d <;> simp [ha, hb] <;> ring
  rw [he]
  exact ((Matrix.le_iff.1 hP1).kronecker PosSemidef.one).add (hP0.kronecker (Matrix.le_iff.1 hQ1))

/-- `‖Φ̃_{S,T}‖ ≤ 1` (copied from `L44Op.vnorm_phiTilde_le`, not imported). -/
theorem l51_vnorm_phiTilde_le {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    vnorm (phiTilde S T ψ) ≤ 1 := by
  by_cases h : gammaN S T ψ = 0
  · rw [phiTilde, vnorm_smul, vnorm_phiState, h]; simp
  · rw [vnorm_phiTilde S T ψ h]

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  {n : ℕ} {C : Finset (Fin n)}
  {G : Game X Y A B} {α : ℝ} {x₀ : X} {y₀ : Y}
  (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)

/-- Line 1605: `Q_{AB|r,x,y}(a,b) = ⟨(U ⊗ V) Φ̃_{r,⊥,⊥}| Â_{r,x}(a) ⊗ B̂_{r,y}(b)
|(U ⊗ V) Φ̃_{r,⊥,⊥}⟩`. -/
theorem l51_qLaw_eq {i : COut C} (r : RR C X Y A B i) (U : Matrix ιA ιA ℂ)
    (V : Matrix ιB ιB ℂ) (x : X) (y : Y) (a : A) (b : B) :
    qLaw G α x₀ y₀ C St r U V x y a b =
      expect ((U ⊗ₖ V) *ᵥ phiT G α x₀ y₀ C St r x₀ y₀)
        (hatA G α x₀ C St r x a ⊗ₖ hatB G α x₀ y₀ C St r y b) := by
  rw [qLaw, expect_mulVec, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- `∑_{a,b} Â_{r,x}(a) ⊗ B̂_{r,y}(b) ≤ 1` (line 1610). -/
theorem l51_sum_hat_kron_le_one (hα0 : 0 < α) (hα1 : α < 1) {i : COut C}
    (r : RR C X Y A B i) (x : X) (y : Y) :
    ∑ p : A × B, hatA G α x₀ C St r x p.1 ⊗ₖ hatB G α x₀ y₀ C St r y p.2 ≤ 1 := by
  rw [Fintype.sum_prod_type, sum_kronecker_sum]
  exact l51_kron_le_one (Matrix.posSemidef_sum _ fun a _ => hatA_posSemidef G hα0 hα1 x₀ St r x a)
    (sum_hatA_le_one St hα0 hα1 r x) (sum_hatB_le_one St hα0 hα1 r y)

/-- The quantum step of `lem:anchorpr_main_lemma` (lines 1648–1703):
`∑_{a,b} |Q_{AB|r,x,y}(a,b) - P_{AB|r,x,y}(a,b)| ≤ 2 ‖(U ⊗ V) Φ̃_{r,⊥,⊥} - Φ̃_{r,x,y}‖`. -/
theorem l51_sum_abs_qLaw_sub_pCond_le (hα0 : 0 < α) (hα1 : α < 1) {i : COut C}
    (r : RR C X Y A B i) (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (x : X) (y : Y) :
    ∑ a, ∑ b, |qLaw G α x₀ y₀ C St r (U : Matrix ιA ιA ℂ) (V : Matrix ιB ιB ℂ) x y a b -
        pCond G α x₀ y₀ St r x y a b| ≤
      2 * vnorm (((U : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) *ᵥ
        phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y) := by
  have h := l51_sum_abs_expect_sub_le
    (fun p : A × B => hatA G α x₀ C St r x p.1 ⊗ₖ hatB G α x₀ y₀ C St r y p.2)
    (fun p => (hatA_posSemidef G hα0 hα1 x₀ St r x p.1).kronecker
      (hatB_posSemidef G hα0 hα1 x₀ y₀ St r y p.2))
    (l51_sum_hat_kron_le_one St hα0 hα1 r x y)
    (((U : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) *ᵥ phiT G α x₀ y₀ C St r x₀ y₀)
    (phiT G α x₀ y₀ C St r x y)
    (by rw [vnorm_kron_unitary]; exact l51_vnorm_phiTilde_le _ _ _)
    (l51_vnorm_phiTilde_le _ _ _)
  rw [Fintype.sum_prod_type] at h
  simpa only [l51_qLaw_eq, pCond, expect] using h

end L51

end BVY4

end MIPStar
