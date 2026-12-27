import Support.Sec7.Geometry

/-! Context measurements. Bob's matrices include the transpose from
the coefficient-matrix convention for bipartite pure states. -/
noncomputable section
namespace Play
open Matrix Finset Sec7
open scoped Matrix.Norms.Frobenius Classical
abbrev Mat (n : Type) := Matrix n n ℂ
variable {n m A : Type} [Fintype n] [Fintype m]

theorem gram (T : Matrix n m ℂ) : ‖T‖ ^ 2 = (Tᴴ * T).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Real.rpow_two,
    Complex.sq_norm, Complex.normSq_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq n] [Fintype A]
structure PVM (A n : Type) [Fintype A] [Fintype n] [DecidableEq n] where
  P : A → Mat n
  adj : ∀ i, (P i)ᴴ = P i
  sq : ∀ i, P i * P i = P i
  ortho : ∀ i j, i ≠ j → P i * P j = 0
  full : ∑ i, P i = 1

namespace PVM
variable (p : PVM A n)
def obs (f : A → Bool) := ∑ i, if f i then -p.P i else p.P i
lemma adj_obs (f : A → Bool) : (p.obs f)ᴴ = p.obs f := by
  rw [obs,conjTranspose_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [p.adj]

lemma obs_right (f : A → Bool) (a : A) :
    p.obs f * p.P a = if f a then -p.P a else p.P a := by
  rw [obs,Finset.sum_mul,sum_eq_single a]
  · split <;> simp [p.sq]
  · intro b _ e
    split <;> simp [p.ortho b a e]
  · simp

lemma obs_left (f : A → Bool) (a : A) :
    p.P a * p.obs f = if f a then -p.P a else p.P a := by
  have e := congrArg Matrix.conjTranspose (p.obs_right f a)
  rw [conjTranspose_mul,p.adj,p.adj_obs] at e
  rw [e]
  split <;> simp [p.adj]

lemma obs_prod (f g : A → Bool) : p.obs f * p.obs g = p.obs (fun i => xor (f i) (g i)) := by
  conv_lhs => rhs; rw [obs]
  conv_rhs => rw [obs]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases h : g i <;> simp only [Bool.false_eq_true,↓reduceIte,mul_neg,obs_right] <;>
    cases h' : f i <;> simp

lemma obs_const : p.obs (fun _ => false) = 1 := by simp [obs,p.full]
lemma obs_sq (f : A → Bool) : p.obs f * p.obs f = 1 := by
  rw [obs_prod,show (fun i => xor (f i) (f i)) = (fun _ => false) by funext i; cases f i <;> rfl,
    obs_const]

lemma unitary_obs (f : A → Bool) : Un (p.obs f) := by
  constructor <;> rw [Matrix.star_eq_conjTranspose,p.adj_obs,p.obs_sq]

theorem partition (T : Matrix n m ℂ) : ∑ a, ‖p.P a * T‖ ^ 2 = ‖T‖ ^ 2 := by
  simp_rw [gram,conjTranspose_mul,p.adj,Matrix.mul_assoc,← Matrix.mul_assoc (p.P _) (p.P _),p.sq]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,p.full,Matrix.one_mul]

theorem opposite (T : Matrix m n ℂ) : ∑ a, ‖T * p.P a‖ ^ 2 = ‖T‖ ^ 2 := by
  have h := p.partition Tᴴ
  rw [Matrix.frobenius_norm_conjTranspose] at h
  refine (sum_congr rfl fun a _ => ?_).trans h
  rw [← Matrix.frobenius_norm_conjTranspose (T * p.P a),conjTranspose_mul,p.adj]

end PVM
end Play
