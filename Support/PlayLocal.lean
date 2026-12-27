import Support.PlayCut
import Support.SlicePolynomial

/-!
All polynomial identities of one classical answer transfer through the
same cut. This includes disjointness of answer projections, which would
be lost if only the multiplication law for parities were used.
-/
noncomputable section
namespace Play
open Matrix Finset MIPStar.Connes.AltPort Slice
open scoped Classical
variable {d k n : ℕ} {Q A : Type} [Fintype A]

def phase (b : Bool) : ℂ := if b then -1 else 1
def scalar (a : A) (v : List (A → Bool)) := (v.map fun f => phase (f a)).prod
def value (a : A) : Poly (A → Bool) → ℂ
  | [] => 0
  | (c,v)::p => c * scalar a v + value a p

def Law (p : Poly (A → Bool)) := ∀ a, value a p = 0

variable (P : PVM A (Fin d))

theorem word_on (v : List (A → Bool)) (a : A) :
    (word P.sign v).val * P.P a = scalar a v • P.P a := by
  induction v with
  | nil => simp [word,scalar]
  | cons f v ih =>
    change P.obs f * (word P.sign v).val * P.P a = (phase (f a) * scalar a v) • P.P a
    rw [Matrix.mul_assoc,ih,Matrix.mul_smul,P.obs_right,mul_comm,SemigroupAction.mul_smul]
    cases f a <;> simp [phase]

theorem eval_on (p : Poly (A → Bool)) (a : A) :
    eval P.sign p * P.P a = value a p • P.P a := by
  induction p with
  | nil => simp [eval,value]
  | cons t p ih =>
    rcases t with ⟨c,v⟩
    rw [eval,Matrix.add_mul,Matrix.smul_mul,word_on,ih,value,add_smul,SemigroupAction.mul_smul]

theorem local_law (p : Poly (A → Bool)) (h : Law p) : eval P.sign p = 0 := by
  calc
    _ = eval P.sign p * (∑ a, P.P a) := by rw [P.full,Matrix.mul_one]
    _ = 0 := by simp [Matrix.mul_sum,eval_on,h _]

def read (W : Index Q A → UnitaryMatrix n) (q : Q) (f : A → Bool) := W (q,f)

def ContextCost (W : Index Q A → UnitaryMatrix n) (q : Q) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ p : Poly (A → Bool), Law p →
    rectHSNorm n (eval (read W q) p) ^ 2 ≤ (fee (fun _ => 1) p)^2 * b

theorem context (s : Strategy Q A (Fin d) (Fin k)) (q : Q)
    (F : Matrix (Fin d) (Fin n) ℂ) (hF : Fᴴ * F = 1) (W : Index Q A → UnitaryMatrix n) :
    ContextCost W q (localError s F W q) := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  intro p h
  let e := err (s.alice q).sign (read W q) F
  have a := residual (s.alice q).sign (read W q) F hF p
  rw [local_law _ p h,Matrix.zero_mul,rectHSNorm_zero,add_zero] at a
  have b (i : A → Bool) : e i ^ 2 ≤ localError s F W q :=
    single_le_sum (fun j _ => sq_nonneg (e j)) (mem_univ i)
  have c : fee (fun i => e i ^ 2) p ≤ fee (fun _ => 1) p * localError s F W q := by
    rw [← fee_sum,← fee_sum (fun _ => 1),Finset.sum_mul]
    exact sum_le_sum fun i _ => by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (b i) (uses_nn p i)
  refine ((pow_le_pow_left₀ (rectHSNorm_nonneg _ _) a 2).trans (fee_cs e p)).trans ?_
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left c (fee_nn (fun _ => zero_le_one) p)

end Play
