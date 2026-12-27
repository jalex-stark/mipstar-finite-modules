import LeanMipstar.QInfo.EntropyRel
import LeanMipstar.QInfo.Mono.Scalar

/-!
# A variational formula behind monotonicity of relative entropy

For positive semidefinite `ρ`, `σ` with eigenbases `(uᵢ, pᵢ)`, `(vⱼ, qⱼ)` and `s > 0`, the
quantity
`intgd E F s = ∑ᵢⱼ |⟨uᵢ, vⱼ⟩|² (pᵢ² / (qⱼ + s pᵢ) - pᵢ / (1 + s))`
(the integrand of the integral representation of the relative entropy) equals
`⟨ρ, (R_σ + s L_ρ)⁻¹ ρ⟩ - Tr ρ / (1 + s)`, and therefore is the supremum over matrices `X` of
`varFun ρ σ s X = 2 Re Tr(Xᴴ ρ) - Tr(Xᴴ X σ) - s Tr(Xᴴ ρ X) - Tr ρ / (1 + s)`.
We prove the two halves directly in the product eigenbasis `|uᵢ⟩⟨vⱼ|`:
`varFun_le_intgd` (upper bound) and `exists_varFun_eq_intgd` (attained).
-/

open Matrix
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar.QInfo.Mono

variable {n k l : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype l]
  [DecidableEq l]

/-- Matrix coefficient `⟨uᵢ, M vⱼ⟩` of `M` in two orthonormal bases. -/
noncomputable def coord (U : ONB k n) (V : ONB l n) (M : Matrix n n ℂ) (i : k) (j : l) : ℂ :=
  star (U.vec i) ⬝ᵥ (M *ᵥ V.vec j)

omit [DecidableEq n] in
lemma star_dotProduct_conjTranspose_mulVec {m : Type*} [Fintype m] (M : Matrix m n ℂ)
    (u : n → ℂ) (w : m → ℂ) :
    star u ⬝ᵥ (Mᴴ *ᵥ w) = star (M *ᵥ u) ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec]

/-- The Hilbert–Schmidt inner product `Tr(Mᴴ N)` in the product basis `|uᵢ⟩⟨vⱼ|`. -/
lemma trace_conjTranspose_mul_coord (U : ONB k n) (V : ONB l n) (M N : Matrix n n ℂ) :
    (Mᴴ * N).trace = ∑ j, ∑ i, star (coord U V M i j) * coord U V N i j := by
  rw [V.trace_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec, U.dotProduct_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord, coord, ONB.star_dotProduct_swap]

lemma star_ofReal_smul (p : ℝ) (u : n → ℂ) : star ((p : ℂ) • u) = (p : ℂ) • star u := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal]

lemma coord_left {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (E : EigenONB ρ k) (V : ONB l n)
    (M : Matrix n n ℂ) (i : k) (j : l) :
    coord E.toONB V (ρ * M) i j = (E.val i : ℂ) * coord E.toONB V M i j := by
  rw [coord, coord, ← mulVec_mulVec, herm_dotProduct_mulVec_comm hρ, E.eigen, star_ofReal_smul,
    smul_dotProduct, smul_eq_mul]

lemma coord_right {σ : Matrix n n ℂ} (U : ONB k n) (F : EigenONB σ l)
    (M : Matrix n n ℂ) (i : k) (j : l) :
    coord U F.toONB (M * σ) i j = (F.val j : ℂ) * coord U F.toONB M i j := by
  rw [coord, coord, ← mulVec_mulVec, F.eigen, mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma coord_self_left {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (E : EigenONB ρ k) (V : ONB l n)
    (i : k) (j : l) :
    coord E.toONB V ρ i j = (E.val i : ℂ) * (star (E.vec i) ⬝ᵥ V.vec j) := by
  rw [coord, herm_dotProduct_mulVec_comm hρ, E.eigen, star_ofReal_smul, smul_dotProduct,
    smul_eq_mul]

/-- The coefficients of `∑ᵢⱼ aᵢⱼ |uᵢ⟩⟨vⱼ|` are `aᵢⱼ`. -/
lemma coord_sum (U : ONB k n) (V : ONB l n) (a : k → l → ℂ) (i : k) (j : l) :
    coord U V (∑ i', ∑ j', a i' j' • vecMulVec (U.vec i') (star (V.vec j'))) i j = a i j := by
  simp [coord, sum_mulVec, smul_mulVec, vecMulVec_mulVec', V.orth, dotProduct_sum,
    dotProduct_smul, U.orth]

lemma re_star_mul_ofReal_mul (x : ℂ) (q : ℝ) :
    (star x * ((q : ℂ) * x)).re = q * Complex.normSq x := by
  rw [mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma eval_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (E : EigenONB A k) (i : k) :
    0 ≤ E.val i := by
  have h := hA.dotProduct_mulVec_nonneg (E.vec i)
  rw [E.dotProduct_mulVec_self] at h
  exact Complex.zero_le_real.mp h

/-- The objective of the variational formula:
`2 Re Tr(Xᴴ ρ) - Tr(Xᴴ X σ) - s Tr(Xᴴ ρ X) - Tr ρ / (1 + s)`. -/
noncomputable def varFun (ρ σ : Matrix n n ℂ) (s : ℝ) (X : Matrix n n ℂ) : ℝ :=
  2 * (Xᴴ * ρ).trace.re - (Xᴴ * (X * σ)).trace.re - s * (Xᴴ * (ρ * X)).trace.re -
    ρ.trace.re / (1 + s)

/-- The integrand `∑ᵢⱼ |⟨uᵢ, vⱼ⟩|² (pᵢ² / (qⱼ + s pᵢ) - pᵢ / (1 + s))` of the integral
representation of the relative entropy. -/
noncomputable def intgd {ρ σ : Matrix n n ℂ} (E : EigenONB ρ k) (F : EigenONB σ l) (s : ℝ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j) *
    (E.val i ^ 2 / (F.val j + s * E.val i) - E.val i / (1 + s))

lemma sum_normSq_row {ρ σ : Matrix n n ℂ} (E : EigenONB ρ k) (F : EigenONB σ l) (i : k) :
    ∑ j, Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j) = 1 := by
  have := F.sum_normSq (E.vec i)
  rw [E.orth_self] at this
  simp only [Complex.one_re] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_conj, ← Complex.star_def, ONB.star_dotProduct_swap]

/-- `varFun` written termwise in the product eigenbasis. -/
lemma varFun_eq_sum {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (E : EigenONB ρ k)
    (F : EigenONB σ l) (s : ℝ) (X : Matrix n n ℂ) :
    varFun ρ σ s X = ∑ i, ∑ j,
      (2 * (star (coord E.toONB F.toONB X i j) *
          ((E.val i : ℂ) * (star (E.vec i) ⬝ᵥ F.vec j))).re -
        (F.val j + s * E.val i) * Complex.normSq (coord E.toONB F.toONB X i j) -
        Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j) * E.val i / (1 + s)) := by
  have h1 : (Xᴴ * ρ).trace.re = ∑ i, ∑ j, (star (coord E.toONB F.toONB X i j) *
      ((E.val i : ℂ) * (star (E.vec i) ⬝ᵥ F.vec j))).re := by
    rw [trace_conjTranspose_mul_coord E.toONB F.toONB, Finset.sum_comm]
    simp only [Complex.re_sum, coord_self_left hρ]
  have h2 : (Xᴴ * (X * σ)).trace.re = ∑ i, ∑ j,
      F.val j * Complex.normSq (coord E.toONB F.toONB X i j) := by
    rw [trace_conjTranspose_mul_coord E.toONB F.toONB, Finset.sum_comm]
    simp only [Complex.re_sum, coord_right, re_star_mul_ofReal_mul]
  have h3 : (Xᴴ * (ρ * X)).trace.re = ∑ i, ∑ j,
      E.val i * Complex.normSq (coord E.toONB F.toONB X i j) := by
    rw [trace_conjTranspose_mul_coord E.toONB F.toONB, Finset.sum_comm]
    simp only [Complex.re_sum, coord_left hρ, re_star_mul_ofReal_mul]
  have h4 : ρ.trace.re = ∑ i, ∑ j, Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j) * E.val i := by
    rw [E.trace_re]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sum_normSq_row, one_mul]
  rw [varFun, h1, h2, h3, h4]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma intgd_term_eq (P p q s : ℝ) (c : ℂ) (hP : P = Complex.normSq c) :
    P * (p ^ 2 / (q + s * p) - p / (1 + s)) =
      Complex.normSq ((p : ℂ) * c) / (q + s * p) - P * p / (1 + s) := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, ← hP]
  ring

/-- **Upper bound**: `varFun ρ σ s X ≤ intgd E F s` for every `X`, when `s > 0`. -/
theorem varFun_le_intgd {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (E : EigenONB ρ k) (F : EigenONB σ l) {s : ℝ} (hs : 0 < s) (X : Matrix n n ℂ) :
    varFun ρ σ s X ≤ intgd E F s := by
  rw [varFun_eq_sum hρ.1 E F, intgd]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hp : 0 ≤ E.val i := eval_nonneg hρ E i
  have hq : 0 ≤ F.val j := eval_nonneg hσ F j
  rw [intgd_term_eq _ _ _ _ (star (E.vec i) ⬝ᵥ F.vec j) rfl]
  have ha : 0 ≤ F.val j + s * E.val i := by positivity
  have hk : F.val j + s * E.val i = 0 →
      (E.val i : ℂ) * (star (E.vec i) ⬝ᵥ F.vec j) = 0 := by
    intro h0
    have : E.val i = 0 := by nlinarith [mul_nonneg hs.le hp]
    rw [this, Complex.ofReal_zero, zero_mul]
  have := quad_le ha hk (coord E.toONB F.toONB X i j)
  linarith

/-- **Attainment**: some `X` (namely `(R_σ + s L_ρ)⁻¹ ρ`) achieves `varFun ρ σ s X = intgd`. -/
theorem exists_varFun_eq_intgd {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (E : EigenONB ρ k) (F : EigenONB σ l) {s : ℝ} (hs : 0 < s) :
    ∃ X, varFun ρ σ s X = intgd E F s := by
  set K : k → l → ℂ := fun i j => (E.val i : ℂ) * (star (E.vec i) ⬝ᵥ F.vec j)
  set A : k → l → ℝ := fun i j => F.val j + s * E.val i
  refine ⟨∑ i, ∑ j, (K i j / (A i j : ℂ)) • vecMulVec (E.vec i) (star (F.vec j)), ?_⟩
  rw [varFun_eq_sum hρ.1 E F, intgd]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coord_sum, intgd_term_eq _ _ _ _ (star (E.vec i) ⬝ᵥ F.vec j) rfl]
  have hp : 0 ≤ E.val i := eval_nonneg hρ E i
  have hq : 0 ≤ F.val j := eval_nonneg hσ F j
  have hk : A i j = 0 → K i j = 0 := by
    intro h0
    have : E.val i = 0 := by simp only [A] at h0; nlinarith [mul_nonneg hs.le hp]
    simp only [K]; rw [this, Complex.ofReal_zero, zero_mul]
  have := quad_eq hk
  simp only [K, A] at this
  linarith

end MIPStar.QInfo.Mono
