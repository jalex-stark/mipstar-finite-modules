import Support.SliceRound
import Support.Sec7.Geometry

/-!
# Polynomial constraints on the rounded signs

A polynomial is a finite complex linear combination of words, including
the empty word. We charge every letter of every term with the absolute
value of its coefficient. No commutation in the range is presumed.
-/

noncomputable section
namespace Slice
open MIPStar.Connes.AltPort Matrix Finset
open scoped Matrix.Norms.Frobenius

variable {d n : ℕ} {I : Type*}

theorem frob {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) :
    rectHSNorm 1 A = ‖A‖ := by simp [rectHSNorm]

theorem normalized (A : CMatrix n) :
    rectHSNorm n A ^ 2 = (Sec7.matrixTrace (Fin n)).Q A := by
  rw [Sec7.Geometry.Q_frob, Fintype.card_fin, rectHSNorm, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

def word (U : I → UnitaryMatrix d) (v : List I) : UnitaryMatrix d := (v.map U).prod

def err (U : I → UnitaryMatrix d) (W : I → UnitaryMatrix n)
    (F : Matrix (Fin d) (Fin n) ℂ) (i : I) :=
  rectHSNorm n ((U i).val * F - F * (W i).val)

variable (U : I → UnitaryMatrix d) (W : I → UnitaryMatrix n) (F : Matrix (Fin d) (Fin n) ℂ)

/-- Telescope from the right. The two outermost factors are unitaries,
so each occurrence costs precisely its own intertwining error. -/
theorem word_bound (v : List I) :
    rectHSNorm n ((word U v).val * F - F * (word W v).val) ≤ (v.map (err U W F)).sum := by
  induction v with
  | nil => change rectHSNorm n ((1 : CMatrix d) * F - F * (1 : CMatrix n)) ≤ 0; simp
  | cons i v ih =>
    change rectHSNorm n ((U i).val * (word U v).val * F -
      F * ((W i).val * (word W v).val)) ≤ err U W F i + (v.map (err U W F)).sum
    have he : (U i).val * (word U v).val * F - F * ((W i).val * (word W v).val) =
        ((U i).val * F - F * (W i).val) * (word W v).val +
        (U i).val * ((word U v).val * F - F * (word W v).val) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [he]
    refine (rectHSNorm_add_le _ _ _).trans ?_
    rw [rectHSNorm_mul_unitary, rectHSNorm_unitary_mul]
    exact add_le_add le_rfl ih

abbrev Poly (I : Type*) := List (ℂ × List I)

def eval : Poly I → CMatrix d
  | [] => 0
  | (c,v) :: p => c • (word U v).val + eval p

def fee (f : I → ℝ) : Poly I → ℝ
  | [] => 0
  | (c,v) :: p => ‖c‖ * (v.map f).sum + fee f p

theorem telescope (p : Poly I) :
    rectHSNorm n (eval U p * F - F * eval W p) ≤ fee (err U W F) p := by
  induction p with
  | nil => simp [eval, fee]
  | cons t p ih =>
    rcases t with ⟨c,v⟩
    rw [eval, eval, fee]
    have he : (c • (word U v).val + eval U p) * F - F * (c • (word W v).val + eval W p) =
        c • ((word U v).val * F - F * (word W v).val) + (eval U p * F - F * eval W p) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      abel
    rw [he]
    refine (rectHSNorm_add_le _ _ _).trans (add_le_add ?_ ih)
    rw [rectHSNorm_smul]
    exact mul_le_mul_of_nonneg_left (word_bound U W F v) (norm_nonneg _)

theorem residual (hFi : Fᴴ * F = 1) (p : Poly I) :
    rectHSNorm n (eval W p) ≤ fee (err U W F) p + rectHSNorm n (eval U p * F) := by
  have he : F * eval W p = (F * eval W p - eval U p * F) + eval U p * F := by abel
  rw [← rectHSNorm_frame_mul n hFi, he]
  refine (rectHSNorm_add_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [rectHSNorm_sub_comm]
  exact telescope U W F p

theorem fee_nn {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (p : Poly I) : 0 ≤ fee f p := by
  have aux (v : List I) : 0 ≤ (v.map f).sum := by
    induction v with
    | nil => simp
    | cons i v ih => simpa only [List.map_cons, List.sum_cons] using add_nonneg (hf i) ih
  induction p with
  | nil => exact le_rfl
  | cons t p ih => exact add_nonneg (mul_nonneg (norm_nonneg _) (aux t.2)) ih

variable [Fintype I] [DecidableEq I]

def uses (p : Poly I) (i : I) := fee (fun j => if i = j then 1 else 0) p

omit [Fintype I] in
theorem uses_nn (p : Poly I) (i : I) : 0 ≤ uses p i :=
  fee_nn (by intro j; split <;> norm_num) p

theorem fee_sum (f : I → ℝ) (p : Poly I) :
    ∑ i, uses p i * f i = fee f p := by
  have aux (v : List I) :
      ∑ i, (v.map (fun j => if i = j then (1 : ℝ) else 0)).sum * f i = (v.map f).sum := by
    induction v with
    | nil => simp
    | cons i v ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      simp
  induction p with
  | nil => simp [uses, fee]
  | cons t p ih =>
    rcases t with ⟨c,v⟩
    unfold uses at *
    simp only [fee, add_mul, Finset.sum_add_distrib, ih, mul_assoc, ← Finset.mul_sum, aux]

theorem fee_cs (f : I → ℝ) (p : Poly I) :
    fee f p ^ 2 ≤ fee (fun _ => 1) p * fee (fun i => f i ^ 2) p := by
  rw [← fee_sum f, ← fee_sum (fun _ => 1), ← fee_sum (fun i => f i ^ 2)]
  simp only [mul_one]
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (fun i _ => uses_nn p i) (fun i _ => mul_nonneg (uses_nn p i) (sq_nonneg _))
    (fun i _ => by ring)


end Slice
