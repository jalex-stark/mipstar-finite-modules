import Support.PlaySigns

/-! Born rule for two contexts and the cost of comparing binary functions. -/
noncomputable section
namespace Play
open Matrix Finset Sec7
open scoped Matrix.Norms.Frobenius Classical
variable {n m A : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Fintype A]

def prob (T : Matrix n m ℂ) (p : PVM A n) (q : PVM A m) (a b : A) :=
  ‖p.P a * T * q.P b‖^2

variable (T : Matrix n m ℂ) (p : PVM A n) (q : PVM A m)

lemma mass : ∑ a, ∑ b, prob T p q a b = ‖T‖ ^ 2 := by
  simp only [prob,PVM.opposite,PVM.partition]

def cost (R : A → A → Prop) :=
  ∑ a, ∑ b, if R a b then 0 else prob T p q a b

lemma cost_nn (R : A → A → Prop) : 0 ≤ cost T p q R := by
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  split
  · exact le_rfl
  · exact sq_nonneg _

lemma cost_anti {R S : A → A → Prop} (h : ∀ a b, R a b → S a b) :
    cost T p q S ≤ cost T p q R := by
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases e : R a b
  · simp [e,h a b e]
  rw [if_neg e]
  split
  · exact sq_nonneg _
  · exact le_rfl

lemma cost_le (R : A → A → Prop) : cost T p q R ≤ ‖T‖ ^ 2 := by
  rw [← mass T p q]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
    split
    · exact sq_nonneg _
    · exact le_rfl

theorem compare (f g : A → Bool) :
    ‖p.obs f * T - T * q.obs g‖^2 = 4 * cost T p q (fun a b => f a = g b) := by
  rw [← mass _ p q,cost,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [prob,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc, p.obs_left,
    Matrix.mul_assoc (p.P a) (T * q.obs g),Matrix.mul_assoc T,q.obs_right]
  have d (x : Matrix n m ℂ) : ‖x+x‖^2 = 4 * ‖x‖^2 := by
    rw [← two_smul ℝ x,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  cases h : f a <;> cases k : g b <;>
    simp [prob,Matrix.mul_assoc,sub_eq_add_neg,d]

theorem self (f : A → Bool) :
    ‖p.obs f * T - T * q.obs f‖^2 ≤ 4 * cost T p q Eq := by
  rw [compare]
  exact mul_le_mul_of_nonneg_left (cost_anti _ _ _ (fun _ _ h => congrArg f h)) (by norm_num)

end Play
