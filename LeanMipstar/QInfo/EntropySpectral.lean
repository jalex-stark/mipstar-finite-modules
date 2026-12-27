import LeanMipstar.QInfo.PartialTrace

/-!
# Spectral toolkit for matrix functions

Infrastructure for the entropy library (BVY, Section 4.1): orthonormal bases of `n → ℂ` written
as plain vectors (`ONB`), orthonormal eigenbases of a matrix (`EigenONB`), and the action of the
continuous functional calculus `cfc f A` of a Hermitian matrix on eigenvectors.

The main point is `cfc_mulVec_of_eigen`: if `A v = c v` then `cfc f A v = f c v`, for *any*
eigenvector, not only the ones chosen by mathlib. Together with `ONB.eq_sum_mulVec` this
computes `cfc f A` from any orthonormal eigenbasis, which is how logarithms of tensor products,
block-diagonal (classical-quantum) matrices and conjugated matrices are computed later.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

section ONB

/-- An orthonormal basis of `n → ℂ` indexed by `k`, given as plain vectors: orthonormality and
completeness `∑ᵢ |vᵢ⟩⟨vᵢ| = 1`. -/
structure ONB (k n : Type*) [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n] where
  /-- The basis vectors. -/
  vec : k → n → ℂ
  /-- Orthonormality. -/
  orth : ∀ i j, star (vec i) ⬝ᵥ vec j = if i = j then 1 else 0
  /-- Completeness. -/
  complete : ∑ i, vecMulVec (vec i) (star (vec i)) = 1

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

lemma vecMulVec_mulVec' (u v w : n → ℂ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp [vecMulVec_mulVec, mul_comm]

lemma trace_mul_vecMulVec (M : Matrix n n ℂ) (a b : n → ℂ) :
    (M * vecMulVec a b).trace = b ⬝ᵥ (M *ᵥ a) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

namespace ONB

variable (B : ONB k n)

lemma orth_self (i : k) : star (B.vec i) ⬝ᵥ B.vec i = 1 := by simp [B.orth]

/-- Every vector expands in an orthonormal basis. -/
lemma expand (v : n → ℂ) : v = ∑ i, (star (B.vec i) ⬝ᵥ v) • B.vec i := by
  conv_lhs => rw [← one_mulVec v, ← B.complete]
  rw [sum_mulVec]
  simp only [vecMulVec_mulVec']

/-- Every matrix is determined by its action on an orthonormal basis. -/
lemma eq_sum_mulVec (M : Matrix n n ℂ) :
    M = ∑ i, vecMulVec (M *ᵥ B.vec i) (star (B.vec i)) := by
  conv_lhs => rw [← mul_one M, ← B.complete]
  rw [Finset.mul_sum]
  simp only [mul_vecMulVec]

/-- Two matrices agreeing on an orthonormal basis are equal. -/
lemma ext_mulVec {M N : Matrix n n ℂ} (h : ∀ i, M *ᵥ B.vec i = N *ᵥ B.vec i) : M = N := by
  rw [B.eq_sum_mulVec M, B.eq_sum_mulVec N]; simp only [h]

/-- The trace in an orthonormal basis. -/
lemma trace_eq (M : Matrix n n ℂ) : M.trace = ∑ i, star (B.vec i) ⬝ᵥ (M *ᵥ B.vec i) := by
  conv_lhs => rw [← mul_one M, ← B.complete]
  rw [Finset.mul_sum, trace_sum]
  simp only [trace_mul_vecMulVec]

/-- Parseval. -/
lemma dotProduct_eq_sum (u v : n → ℂ) :
    star u ⬝ᵥ v = ∑ i, (star u ⬝ᵥ B.vec i) * (star (B.vec i) ⬝ᵥ v) := by
  conv_lhs => rw [B.expand v]
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, mul_comm]

lemma star_dotProduct_swap (u v : n → ℂ) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  rw [star_dotProduct, star_star, dotProduct_comm]

/-- Parseval for norms: `∑ᵢ |⟨vᵢ, u⟩|² = ⟨u, u⟩`. -/
lemma sum_normSq (u : n → ℂ) :
    ∑ i, Complex.normSq (star (B.vec i) ⬝ᵥ u) = (star u ⬝ᵥ u).re := by
  rw [B.dotProduct_eq_sum u u, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set z := star (B.vec i) ⬝ᵥ u
  rw [← star_dotProduct_swap (B.vec i) u]
  change _ = (starRingEnd ℂ z * z).re
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

end ONB

end ONB

section Eigen

variable {k n : Type*} [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-- An orthonormal eigenbasis of `A`, with real eigenvalues `val`. -/
structure EigenONB (A : Matrix n n ℂ) (k : Type*) [Fintype k] [DecidableEq k]
    extends ONB k n where
  /-- The eigenvalues. -/
  val : k → ℝ
  /-- The eigenvalue equation. -/
  eigen : ∀ i, A *ᵥ vec i = (val i : ℂ) • vec i

namespace EigenONB

variable {A : Matrix n n ℂ} (E : EigenONB A k)

/-- Spectral decomposition from an eigenbasis. -/
lemma eq_sum : A = ∑ i, (E.val i : ℂ) • vecMulVec (E.vec i) (star (E.vec i)) := by
  conv_lhs => rw [E.eq_sum_mulVec A]
  simp only [E.eigen, smul_vecMulVec]

lemma dotProduct_mulVec_self (i : k) : star (E.vec i) ⬝ᵥ (A *ᵥ E.vec i) = E.val i := by
  rw [E.eigen, dotProduct_smul, E.orth_self, smul_eq_mul, mul_one]

/-- The trace is the sum of the eigenvalues. -/
lemma trace_eq_sum : A.trace = ∑ i, (E.val i : ℂ) := by
  rw [E.trace_eq A]; simp only [E.dotProduct_mulVec_self]

end EigenONB

omit [DecidableEq n] in
/-- `⟨u, A v⟩ = ⟨A u, v⟩` for Hermitian `A`. -/
lemma herm_dotProduct_mulVec_comm {A : Matrix n n ℂ} (hA : A.IsHermitian) (u v : n → ℂ) :
    star u ⬝ᵥ (A *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
  rw [star_mulVec, hA.eq, dotProduct_mulVec]

/-- The orthonormal eigenbasis chosen by mathlib. -/
noncomputable def eigenONB {A : Matrix n n ℂ} (hA : A.IsHermitian) : EigenONB A n where
  vec i := ⇑(hA.eigenvectorBasis i)
  orth i j := by
    have := (orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  complete := by
    have h := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    rw [← h]
    ext a c
    simp [mul_apply, vecMulVec_apply, Matrix.sum_apply, star_apply]
  val := hA.eigenvalues
  eigen i := hA.mulVec_eigenvectorBasis i

/-- The matrix function of a Hermitian matrix as a sum over mathlib's eigenbasis. -/
lemma cfc_eq_sum_eigenONB {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) •
      vecMulVec ((eigenONB hA).vec i) (star ((eigenONB hA).vec i)) := by
  rw [hA.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  ext a c
  simp [mul_apply, vecMulVec_apply, Matrix.sum_apply, star_apply, eigenONB, diagonal_apply,
    mul_comm, mul_assoc]

/-- **`cfc f A` acts on every eigenvector of `A` by `f` of the eigenvalue.** -/
theorem cfc_mulVec_of_eigen {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : n → ℂ}
    {c : ℝ} (hv : A *ᵥ v = (c : ℂ) • v) : cfc f A *ᵥ v = ((f c : ℝ) : ℂ) • v := by
  set E := eigenONB hA
  have key : ∀ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) * (star (E.vec i) ⬝ᵥ v) =
      ((f c : ℝ) : ℂ) * (star (E.vec i) ⬝ᵥ v) := by
    intro i
    have h1 : star (E.vec i) ⬝ᵥ (A *ᵥ v) = (c : ℂ) * (star (E.vec i) ⬝ᵥ v) := by
      rw [hv, dotProduct_smul, smul_eq_mul]
    rw [herm_dotProduct_mulVec_comm hA, E.eigen, star_smul, smul_dotProduct] at h1
    have h2 : ((hA.eigenvalues i : ℂ) - c) * (star (E.vec i) ⬝ᵥ v) = 0 := by
      have : star ((E.val i : ℂ)) = (hA.eigenvalues i : ℂ) := by simp [E, eigenONB]
      rw [smul_eq_mul, this] at h1
      rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · rw [sub_eq_zero, Complex.ofReal_inj] at h; rw [h]
    · rw [h, mul_zero, mul_zero]
  rw [cfc_eq_sum_eigenONB hA f, sum_mulVec]
  conv_rhs => rw [E.expand v, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec', smul_smul, smul_smul, key i]

/-- `cfc f A` in any orthonormal eigenbasis. -/
theorem EigenONB.cfc_mulVec {A : Matrix n n ℂ} (hA : A.IsHermitian) (E : EigenONB A k)
    (f : ℝ → ℝ) (i : k) : cfc f A *ᵥ E.vec i = ((f (E.val i) : ℝ) : ℂ) • E.vec i :=
  cfc_mulVec_of_eigen hA f (E.eigen i)

/-- `cfc f A` as a spectral sum over any orthonormal eigenbasis. -/
theorem EigenONB.cfc_eq_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) (E : EigenONB A k)
    (f : ℝ → ℝ) :
    cfc f A = ∑ i, ((f (E.val i) : ℝ) : ℂ) • vecMulVec (E.vec i) (star (E.vec i)) := by
  conv_lhs => rw [E.eq_sum_mulVec (cfc f A)]
  simp only [E.cfc_mulVec hA, smul_vecMulVec]

/-- `Tr(ρ · f(σ)) = ∑ₖ f(qₖ) ⟨wₖ, ρ wₖ⟩` in any orthonormal eigenbasis `(wₖ, qₖ)` of `σ`. -/
theorem EigenONB.trace_mul_cfc {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (F : EigenONB σ k)
    (ρ : Matrix n n ℂ) (f : ℝ → ℝ) :
    (ρ * cfc f σ).trace = ∑ i, ((f (F.val i) : ℝ) : ℂ) * (star (F.vec i) ⬝ᵥ (ρ *ᵥ F.vec i)) := by
  rw [F.trace_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec, F.cfc_mulVec hσ, mulVec_smul, dotProduct_smul, smul_eq_mul]

end Eigen

end MIPStar.QInfo
