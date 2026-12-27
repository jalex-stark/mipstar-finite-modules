import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
The real part of a positive tracial functional suffices for the finite
block estimates. The concrete instance at the end uses normalized trace.
-/
noncomputable section
open Finset
namespace Sec7

structure Tr (A : Type*) [Ring A] [StarRing A] where
  τ : A →+ ℝ
  cycle : ∀ x y, τ (x * y) = τ (y * x)
  pos : ∀ x, 0 ≤ τ (star x * x)

variable {A : Type*} [Ring A] [StarRing A]

structure Un (u : A) : Prop where
  left : star u * u = 1
  right : u * star u = 1

structure Proj (p : A) : Prop where
  symm : star p = p
  sq : p * p = p

def bracket (x y : A) := x * y - y * x

namespace Tr
variable (t : Tr A)

def Q (x : A) := t.τ (star x * x)
lemma nn (x : A) : 0 ≤ t.Q x := t.pos x

@[simp] lemma Q_zero : t.Q 0 = 0 := by simp [Q]
@[simp] lemma Q_star (x : A) : t.Q (star x) = t.Q x := by
  simp only [Q, star_star, t.cycle x (star x)]
@[simp] lemma Q_neg (x : A) : t.Q (-x) = t.Q x := by simp [Q]
lemma Q_sub_swap (x y : A) : t.Q (x-y) = t.Q (y-x) := by
  rw [← t.Q_neg (x-y), neg_sub]
lemma para (x y : A) : t.Q (x+y) + t.Q (x-y) = 2*t.Q x + 2*t.Q y := by
  simp only [Q, star_add, star_sub, add_mul, mul_add, mul_sub, sub_mul, map_add, map_sub]
  ring
lemma plus (x y : A) : t.Q (x+y) ≤ 2*t.Q x + 2*t.Q y := by
  linarith [t.para x y, t.nn (x-y)]
lemma minus (x y : A) : t.Q (x-y) ≤ 2*t.Q x + 2*t.Q y := by
  linarith [t.para x y, t.nn (x+y)]

lemma un_left {u : A} (hu : Un u) (x : A) : t.Q (u*x) = t.Q x := by
  simp only [Q, star_mul, ← mul_assoc, mul_assoc (star x) (star u) u, hu.left, mul_one]
lemma un_right {u : A} (hu : Un u) (x : A) : t.Q (x*u) = t.Q x := by
  rw [← t.Q_star, star_mul, t.un_left (u := star u) ⟨by simpa using hu.right,
    by simpa using hu.left⟩, t.Q_star]
lemma proj_left {p : A} (hp : Proj p) (x : A) : t.Q (p*x) ≤ t.Q x := by
  have h := t.nn (x-p*x)
  simp only [Q, star_sub, star_mul, hp.symm, sub_mul, mul_sub, ← mul_assoc,
    mul_assoc (star x) p p, hp.sq, map_sub] at h ⊢
  linarith
lemma proj_right {p : A} (hp : Proj p) (x : A) : t.Q (x*p) ≤ t.Q x := by
  rw [← t.Q_star, star_mul, hp.symm, ← t.Q_star x]
  exact t.proj_left hp _

lemma weighted (x y : A) (k : ℕ) :
    (k:ℝ)*t.Q (x+y) ≤ ((k:ℝ)+1)*((k:ℝ)*t.Q x + t.Q y) := by
  have h := t.nn (k • x - y)
  simp only [Q, star_add, star_sub, add_mul, mul_add, mul_sub, sub_mul,
    star_nsmul, smul_mul_assoc, mul_smul_comm, map_sub, map_add, map_nsmul] at h ⊢
  simp only [nsmul_eq_mul] at h
  linarith

lemma orth_sum {ι : Type*} [Fintype ι] (a : ι → A)
    (h : ∀ i j, i ≠ j → star (a i) * a j = 0) :
    t.Q (∑ i, a i) = ∑ i, t.Q (a i) := by
  simp only [Q, star_sum, sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_eq_single i]
  · exact fun j _ hj => h i j (Ne.symm hj)
  · simp
lemma orth_sum' {ι : Type*} [Fintype ι] (a : ι → A)
    (h : ∀ i j, i ≠ j → a i * star (a j) = 0) :
    t.Q (∑ i, a i) = ∑ i, t.Q (a i) := by
  rw [← t.Q_star, star_sum, t.orth_sum (fun i => star (a i)) (by simpa using h)]
  simp only [Q_star]

end Tr

open Matrix in
def matrixTrace (n : Type*) [Fintype n] [DecidableEq n] : Tr (Matrix n n ℂ) where
  τ := { toFun := fun x => x.trace.re / (Fintype.card n : ℝ)
         map_zero' := by simp
         map_add' := by simp [add_div] }
  cycle := by intro x y; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, trace_mul_comm x y]
  pos := by
    intro x
    change 0 ≤ (star x * x).trace.re / (Fintype.card n : ℝ)
    apply div_nonneg _ (Nat.cast_nonneg _)
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by
      nlinarith [sq_nonneg (x j i).re, sq_nonneg (x j i).im]

end Sec7
