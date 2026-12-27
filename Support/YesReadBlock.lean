import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing

/-! The block read in the group of units of a matrix ring. The coefficient
ring may be noncommutative and the three positions lie in a block of
arbitrary finite size. -/
noncomputable section
namespace YesRead
open Matrix
variable {N R : Type} [DecidableEq N] [Fintype N] [Ring R]
local notation "M" => Matrix N N R

def U (i j : N) (x : R) : M := 1 + single i j x
def D (i : N) (x : R) : M := U i i (x - 1)

lemma U_add {i j : N} (h : i ≠ j) (a b : R) : U i j a * U i j b = U i j (a+b) := by
  unfold U
  rw [add_mul,one_mul,mul_add,mul_one,
    single_mul_single_of_ne _ _ _ _ h.symm,add_zero,single_add]
  abel

omit [Fintype N] in
@[simp] lemma U_zero (i j : N) : U i j (0 : R) = 1 := by simp [U]
omit [Fintype N] in
@[simp] lemma D_one (i : N) : D i (1 : R) = 1 := by simp [D]

lemma D_mul (i : N) (a b : R) : D i a * D i b = D i (a*b) := by
  unfold D U
  rw [add_mul,one_mul,mul_add,mul_one,single_mul_single_same,
    add_assoc,← single_add,← single_add]
  congr 2
  noncomm_ring

def root {i j : N} (h : i ≠ j) (a : R) : Mˣ where
  val := U i j a
  inv := U i j (-a)
  val_inv := by rw [U_add h,add_neg_cancel,U_zero]
  inv_val := by rw [U_add h,neg_add_cancel,U_zero]

def scale (i : N) (a : Rˣ) : Mˣ where
  val := D i a.val
  inv := D i a.inv
  val_inv := by rw [D_mul,a.val_inv,D_one]
  inv_val := by rw [D_mul,a.inv_val,D_one]

lemma scale_mul (i : N) (a b : Rˣ) : scale i (a*b) = scale i a * scale i b :=
  Units.ext (D_mul i a.val b.val).symm
lemma scale_one (i : N) : scale i (1:Rˣ) = 1 := Units.ext (D_one i)

lemma root_linear {i j : N} (h : i ≠ j) (a b : R) :
    root h (a+b) = root h a * root h b := Units.ext (U_add h a b).symm

lemma root_injective {i j : N} (h : i ≠ j) :
    Function.Injective (root (R := R) h) := by
  intro a b e
  have he : U i j a = U i j b := congrArg Units.val e
  simpa [U] using congrArg (fun A : M => A i j) he

lemma conjugate {i j : N} (h : i ≠ j) (a : Rˣ) (b : R) :
    scale i a * root h b * (scale i a)⁻¹ = root h (a.val*b) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  change D i a.val * U i j b = U i j (a.val*b) * D i a.val
  unfold D U
  simp only [add_mul,mul_add,one_mul,mul_one,single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h.symm,add_zero]
  rw [add_assoc,add_comm (single i j b),← add_assoc,add_assoc (1:M) (single i i _),
    ← single_add]
  simp [sub_mul]
  abel

def comm {A : Type} [Group A] (u v : A) := u * v * (u⁻¹ * v⁻¹)

lemma comm_root {i j k : N} (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) (c b : R) :
    comm (root h c) (root h' b) = root h'' (c*b) := by
  have eq : root h c * root h' b = root h'' (c*b) * root h' b * root h c := by
    apply Units.ext
    change U i j c * U j k b = U i k (c*b) * U j k b * U i j c
    unfold U
    simp only [add_mul,mul_add,one_mul,mul_one,single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ h'.symm,single_mul_single_of_ne _ _ _ _ h''.symm,zero_mul]
    abel
  rw [comm,eq,← mul_assoc,mul_inv_cancel_right,mul_inv_cancel_right]

theorem block {i j k : N} (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k)
    (c b : R) (v : Rˣ) :
    comm (root h c) (scale j v * root h' b * (scale j v)⁻¹) = root h'' (c*v.val*b) := by
  rw [conjugate,comm_root h h' h'',mul_assoc]

end YesRead
