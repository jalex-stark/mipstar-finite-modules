import Support.PlayGame

/-!
Common dilation by a reflection. The initial inclusion is independent of
the question. Only the measurement depends on the selected isometry.
-/
noncomputable section
namespace Play
open Matrix Finset
open scoped Classical
variable {n m A : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem swap (J V : Matrix m n ℂ) (j : Jᴴ * J = 1) (v : Vᴴ * V = 1)
    (perp : Jᴴ * V = 0) :
    ∃ U : Mat m, Uᴴ = U ∧ U * U = 1 ∧ U * J = V := by
  let X := J - V
  have p : Vᴴ * J = 0 := by
    simpa using congrArg Matrix.conjTranspose perp
  have a : Xᴴ * J = 1 := by simp [X,Matrix.sub_mul,j,p]
  have b : Xᴴ * X = 1 + 1 := by
    simp [X,Matrix.sub_mul,Matrix.mul_sub,j,v,p,perp]
  let D := X * Xᴴ
  have e : D * D = D + D := by
    unfold D
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,b,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add]
  refine ⟨1-D,by simp [D],?_,?_⟩
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,e]; abel
  · rw [Matrix.sub_mul,Matrix.one_mul,show D * J = X by
      rw [show D = X * Xᴴ from rfl,Matrix.mul_assoc,a,Matrix.mul_one]]
    exact sub_sub_cancel _ _

variable [Fintype A]

def PVM.rotate (p : PVM A m) (U : Mat m) (h : Uᴴ = U) (e : U * U = 1) : PVM A m where
  P i := U * p.P i * U
  adj i := by simp [h,p.adj,Matrix.mul_assoc]
  sq i := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U,← Matrix.mul_assoc U U,e,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc U (p.P i),p.sq]
  ortho i j ij := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U,← Matrix.mul_assoc U U,e,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc U (p.P i),p.ortho _ _ ij,Matrix.mul_zero,Matrix.zero_mul]
  full := by rw [← Matrix.sum_mul,← Matrix.mul_sum,p.full,Matrix.mul_one,e]

def PVM.diag (tag : m → A) : PVM A m where
  P a := diagonal fun i => if tag i = a then 1 else 0
  adj a := by ext i j; by_cases e : i = j <;> simp [e,Ne.symm,apply_ite]
  sq a := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  ortho a b ab := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases e : i = j
    · subst j
      by_cases t : tag i = a <;> simp [t,ab]
    · simp [e]
  full := by
    ext i j
    by_cases e : i = j <;> simp [Matrix.sum_apply,one_apply,e]

end Play
