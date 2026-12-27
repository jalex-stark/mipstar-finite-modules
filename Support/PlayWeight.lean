import Support.PlayGame

/-! Charge all predicates at both endpoints by occurrence. -/
noncomputable section
namespace Play.Game
open Matrix Finset
open scoped Classical Matrix.Norms.Frobenius
variable {n m Q A Ω : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Fintype A] [Fintype Ω] (G : Game Q A Ω) (s : Strategy Q A n m)

def freq (i : Index Q A) := ∑ w,
  ((if (G.l w).1 = i.1 then G.μ w else 0) + (if (G.r w).1 = i.1 then G.μ w else 0))

omit [Fintype A] in
theorem freq_nn (i : Index Q A) : 0 ≤ G.freq i := by
  refine sum_nonneg fun w _ => add_nonneg ?_ ?_ <;> split <;> first | exact G.nn _ | exact le_rfl

theorem weights [Fintype Q] (u : Index Q A → ℝ) :
    (∑ i, G.freq i * u i) = ∑ w, G.μ w *
      ((∑ f, u ((G.l w).1,f)) + (∑ f, u ((G.r w).1,f))) := by
  simp only [freq,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [Fintype.sum_prod_type,add_mul,ite_mul,zero_mul,sum_add_distrib]
  rw [sum_comm,sum_comm (f:=fun x : Q => fun y : A → Bool =>
    if (G.r w).1 = x then G.μ w * u (x,y) else 0)]
  simp [mul_add,Finset.mul_sum]

def count (A : Type) [Fintype A] : ℝ := Fintype.card (A → Bool)

theorem total_freq [Fintype Q] : ∑ i, G.freq i = 2 * count A := by
  have h := G.weights (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,← sum_mul,G.total,one_mul] at h
  rw [h,two_mul,count]

theorem average_sq {I : Type} [Fintype I] (a u : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i * u i)^2 ≤ (∑ i, a i) * ∑ i, a i * u i ^ 2 := by
  let x i := Real.sqrt (a i)
  have e (i) : x i ^ 2 = a i := Real.sq_sqrt (ha i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ x (fun i => x i * u i)
  simpa only [← mul_assoc,← sq,mul_pow,e] using h

theorem mirror_sq [Fintype Q] :
    (∑ i, G.freq i * s.mirror i ^ 2) ≤ count A * 12 * G.loss s := by
  have g (q : Q) : (∑ f, s.mirror (q,f) ^ 2) ≤ count A * (4 * s.sync q) := by
    have e := sum_le_sum (s:=univ) fun f _ => s.mirror_le (q,f)
    simpa [count] using e
  rw [weights,loss,Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm (count A * 12)]
  apply mul_le_mul_of_nonneg_left _ (G.nn w)
  refine (add_le_add (g _) (g _)).trans ?_
  have b : 0 ≤ G.disagree s w := cost_nn _ _ _ _
  have h : 0 ≤ count A := Nat.cast_nonneg _
  unfold part
  linarith only [mul_nonneg h b]

theorem mirrors [Fintype Q] :
    (∑ i, G.freq i * (2 * Real.sqrt 2 * s.mirror i)) ≤
      Real.sqrt (192 * count A ^ 2 * G.loss s) := by
  simp_rw [mul_left_comm (G.freq _) (2 * Real.sqrt 2), ← Finset.mul_sum]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have e := average_sq G.freq s.mirror (G.freq_nn)
  rw [G.total_freq] at e
  have h := e.trans (mul_le_mul_of_nonneg_left (G.mirror_sq s)
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  linarith only [h]

end Play.Game
