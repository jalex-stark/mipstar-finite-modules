import Support.SosCone
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-! The group-algebra average on a finite additive axis is a projection.
No injectivity is required of the axis maps. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate Finset
variable {K G : Type} [Field K] [Group G]

def Axis (x : K → G) := ∀ a b, x (a+b) = x a * x b
variable {x y z : K → G}
lemma Axis.zero (a : Axis x) : x 0 = 1 := by
  apply mul_left_cancel (a:=x 0)
  rw [← a,zero_add,mul_one]
lemma Axis.neg (a : Axis x) (s : K) : x (-s) = (x s)⁻¹ := by
  apply mul_left_cancel (a:=x s)
  rw [← a,add_neg_cancel,a.zero,mul_inv_cancel]
variable [Fintype K]

def mean (x : K → G) : GA G := (Fintype.card K : ℝ)⁻¹ • ∑ t, U (x t)

lemma Axis.absorb (a : Axis x) (s : K) : U (x s) * mean x = mean x := by
  rw [mean,mul_smul_comm,Finset.mul_sum]
  simp only [U_mul,← a _ _]
  exact congrArg ((Fintype.card K : ℝ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.addLeft s) (fun t => U (x t)))

lemma Axis.keep (a : Axis x) (s : K) : mean x * U (x s) = mean x := by
  rw [mean,smul_mul_assoc,Finset.sum_mul]
  simp only [U_mul,← a _ _]
  exact congrArg ((Fintype.card K : ℝ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.addRight s) (fun t => U (x t)))

lemma Axis.proj (a : Axis x) : Proj (mean x) := by
  constructor
  · rw [mean,adj_smul,adj_sum]
    simp only [adj_U,← a.neg]
    exact congrArg ((Fintype.card K : ℝ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.neg K) (fun t => U (x t)))
  · conv_lhs => lhs; rw [mean]
    rw [smul_mul_assoc,Finset.sum_mul]
    simp only [a.absorb,sum_const,card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (Fintype.card K : ℝ) ≠ 0)]

omit [Field K] in
lemma on_means (c : GA G) (h : ∀ a b, c*(U (x a)*U (y b)) = c*(U (y b)*U (x a))) :
    c*(mean x*mean y) = c*(mean y*mean x) := by
  simp only [mean,smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum,← Finset.smul_sum]
  rw [sum_comm]
  simp only [h]

omit [Field K] in
lemma mean_comm (h : ∀ a b, x a*y b = y b*x a) : mean x*mean y = mean y*mean x := by
  simpa only [one_mul] using on_means (x:=x) (y:=y) 1 (by intro a b; rw [U_mul,U_mul,h])

lemma mean_fix (hz : Axis z)
    (h : ∀ a b, x a*y b = z (a*b)*(y b*x a)) :
    mean z*(mean x*mean y) = mean z*(mean y*mean x) := by
  apply on_means
  intro a b
  rw [U_mul,U_mul,h,← U_mul,← mul_assoc,hz.keep]

lemma diagonal (hy : Axis y) (hz : Axis z)
    (h : ∀ a b, x a*y b = z (a*b)*(y b*x a)) (a : K) (ha : a ≠ 0) :
    mean y * U (x a) * mean y = mean z * (U (x a) * mean y) := by
  have swap (b : K) : y b*x a = z (-a*b) * (x a*y b) := by
    rw [h,← mul_assoc,← hz,neg_mul,neg_add_cancel,hz.zero,one_mul]
  have line (b : K) : U (y b) * U (x a) * mean y =
      U (z (-a*b)) * (U (x a) * mean y) := by
    rw [U_mul,swap,← U_mul,← U_mul,mul_assoc,mul_assoc,hy.absorb]
  conv_lhs => lhs; lhs; rw [mean]
  rw [smul_mul_assoc,smul_mul_assoc,Finset.sum_mul,Finset.sum_mul]
  conv_rhs => lhs; rw [mean]
  rw [smul_mul_assoc,Finset.sum_mul]
  simp only [line]
  exact congrArg ((Fintype.card K : ℝ)⁻¹ • ·) (Equiv.sum_comp
    (Equiv.mulLeft₀ (-a) (neg_ne_zero.mpr ha)) (fun t => U (z t) * (U (x a) * mean y)))

lemma compress (hx : Axis x) (hy : Axis y) (hz : Axis z)
    (h : ∀ a b, x a*y b = z (a*b)*(y b*x a)) :
    (1-mean z)*(mean y * mean x * mean y) =
      (Fintype.card K : ℝ)⁻¹ • ((1-mean z)*mean y) := by
  conv_lhs => rhs; lhs; rhs; rw [mean]
  rw [mul_smul_comm,smul_mul_assoc,mul_smul_comm,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_eq_single (0:K)]
  · rw [hx.zero,U_one,mul_one,hy.proj.idem]
  · intro b _ hb
    rw [diagonal hy hz h b hb,← mul_assoc,sub_mul,one_mul,hz.proj.idem,sub_self,zero_mul]
  · simp

end RootSOS
