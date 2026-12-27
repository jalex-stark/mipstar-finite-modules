import LeanMipstar.Game.Basic
import Support.PlayGeneral

/-! Convert in both directions between coefficient matrices and tensor-product
states, including the answer equivalence and the transpose on Bob's effects. -/
noncomputable section
namespace FiniteModules.Tensor
open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.Frobenius

variable {n m Q A P B : Type} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Fintype A] [Fintype B]

omit [DecidableEq n] [DecidableEq m] in
theorem joint (T : Matrix n m ℂ) (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    star (vec Tᵀ) ⬝ᵥ ((X ⊗ₖ Y) *ᵥ vec Tᵀ) = (Tᴴ * X * T * Yᵀ).trace := by
  rw [kronecker_mulVec_vec, star_vec_dotProduct_vec, ← Matrix.trace_transpose,
    transpose_mul, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    show Tᵀᴴᵀ = Tᴴ from rfl, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem norm (T : Matrix n m ℂ) : star (vec Tᵀ) ⬝ᵥ vec Tᵀ = 1 ↔ ‖T‖ = 1 := by
  have h := joint T 1 1
  rw [one_kronecker_one, one_mulVec, transpose_one, Matrix.mul_one, Matrix.mul_one] at h
  rw [h]
  constructor
  · intro he
    have hn := Play.gram T
    rw [he,Complex.one_re] at hn
    nlinarith only [hn,norm_nonneg T]
  · intro hn
    apply Complex.ext
    · rw [← Play.gram, hn, one_pow, Complex.one_re]
    · have e := congrArg Complex.im (Matrix.trace_conjTranspose (Tᴴ*T))
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_im] at e
      rw [Complex.one_im]
      linarith

def pull (f : Q → P) (a : A ≃ B) (s : MIPStar.QStrategy P P B B n m) :
    Play.State Q A n m where
  T := of fun i j => s.ψ (i,j)
  norm := (norm _).mp s.norm_ψ
  alice q := {
    E b := (s.alice (f q)).E (a b)
    pos b := (s.alice _).posSemidef _
    full := (Equiv.sum_comp a (s.alice (f q)).E).trans (s.alice _).sum_eq_one }
  bob q := {
    E b := ((s.bob (f q)).E (a b))ᵀ
    pos b := ((s.bob _).posSemidef _).transpose
    full := by rw [← Matrix.transpose_sum, Equiv.sum_comp a (s.bob (f q)).E,
      (s.bob _).sum_eq_one, transpose_one] }

theorem pull_joint (f : Q → P) (a : A ≃ B) (s : MIPStar.QStrategy P P B B n m)
    (q r : Q) (i j : A) :
    (pull f a s).joint q r i j = s.corr (f q) (f r) (a i) (a j) :=
  congrArg Complex.re (joint (pull f a s).T ((s.alice (f q)).E (a i))
    ((s.bob (f r)).E (a j))).symm

def push (g : P → Q) (a : A ≃ B) (s : Play.State Q A n m) :
    MIPStar.QStrategy P P B B n m where
  ψ := vec s.Tᵀ
  norm_ψ := (norm s.T).mpr s.norm
  alice p := {
    E b := (s.alice (g p)).E (a.symm b)
    posSemidef _ := (s.alice _).pos _
    sum_eq_one := (Equiv.sum_comp a.symm (s.alice (g p)).E).trans (s.alice _).full }
  bob p := {
    E b := ((s.bob (g p)).E (a.symm b))ᵀ
    posSemidef _ := ((s.bob _).pos _).transpose
    sum_eq_one := by rw [← Matrix.transpose_sum, Equiv.sum_comp a.symm (s.bob (g p)).E,
      (s.bob _).full, transpose_one] }

theorem push_joint (g : P → Q) (a : A ≃ B) (s : Play.State Q A n m)
    (q r : P) (i j : B) :
    (push g a s).corr q r i j = s.joint (g q) (g r) (a.symm i) (a.symm j) := by
  change (star (vec s.Tᵀ) ⬝ᵥ (((s.alice (g q)).E (a.symm i) ⊗ₖ
    ((s.bob (g r)).E (a.symm j))ᵀ) *ᵥ vec s.Tᵀ)).re = _
  rw [joint, transpose_transpose]
  rfl

theorem nonneg [Fintype Q] (s : Play.State Q A n m) (q r : Q) (i j : A) :
    0 ≤ s.joint q r i j := by
  have h := (push id (Equiv.refl _) s).corr_isProb.1 q r i j
  rw [push_joint] at h
  exact h

end FiniteModules.Tensor
