import Support.Sec4.Characters

/-!
Finite one-vertex estimates for Section 4. We use the verified character
decoder. At small distance the two decoded rows must coincide unless the
original errors already cover that distance.
-/
noncomputable section
open Finset Sign Sec4.Decode
namespace Improve
variable {V L : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
  [Fintype L] [Nonempty L] {c : L → V → ℝ}

lemma miss_triangle (u v w : ℝ) : miss u w ≤ miss u v + miss v w := by
  by_cases h : u = v
  · subst v
    simp [miss]
  by_cases k : v = w
  · subst w
    simp [miss]
  unfold miss
  split_ifs <;> norm_num

omit [AddCommGroup V] [DecidableEq V] in
lemma row_triangle (a b g : V → ℝ) :
    Sec4.Decode.dist a g ≤ Sec4.Decode.dist a b + Sec4.Decode.dist b g := by
  unfold Sec4.Decode.dist
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => miss_triangle _ _ _)
    (Nat.cast_nonneg _)

omit [AddCommGroup V] [DecidableEq V] in
lemma row_symm (a b : V → ℝ) : Sec4.Decode.dist a b = Sec4.Decode.dist b a := by
  unfold Sec4.Decode.dist
  congr 1
  apply sum_congr rfl
  intro i _
  unfold miss
  by_cases h : a i = b i
  · simp [h]
  · simp [h, Ne.symm h]

omit [AddCommGroup V] [DecidableEq V] in
lemma row_nn (a b : V → ℝ) : 0 ≤ Sec4.Decode.dist a b :=
  div_nonneg (sum_nonneg fun _ _ => miss_nonneg _ _) (Nat.cast_nonneg _)

theorem row_separation (hc : Characters c) (a b : V → ℝ) (ha : ∀ v, a v ^ 2 = 1)
    (hb : ∀ v, b v ^ 2 = 1) :
    Sec4.Decode.dist a b ≤ e a + e b +
       if 1/16 ≤ Sec4.Decode.dist a b then (1:ℝ) else 0 := by
  split
  · exact (Sec4.Decode.dist_le_one _ _).trans
      (le_add_of_nonneg_left (add_nonneg (e_nonneg _) (e_nonneg _)))
  · rename_i h
    rw [add_zero]
    by_contra! hsmall
    have ha' : e a < 1/16 := by linarith [e_nonneg b]
    have hb' : e b < 1/16 := by linarith [e_nonneg a]
    have ca := good_distance c hc _ ha ha'
    have cb := good_distance c hc _ hb hb'
    have agree : corrected c a = corrected c b := by
      funext z
      refine local_uniqueness (fun _ => 1) (by simp) (by simp) a a _ _
        (corrected_sq c hc a) (corrected_add c hc a) (corrected_add c hc b)
        ?_ (by simp) z rfl
      linarith only [h,hsmall,ca,cb,row_triangle a b (corrected c b)]
    rw [agree] at ca
    rw [row_symm] at cb
    linarith only [row_triangle a (corrected c b) b,ca,cb,hsmall]

omit [Fintype V] [DecidableEq V] in
lemma point_lip (a b : V → ℝ) (u v : V) :
    errors a u v ≤ errors b u v + miss (a u) (b u) + miss (a v) (b v) +
      miss (a (u+v)) (b (u+v)) := by
  by_cases hu : a u = b u
  · by_cases hv : a v = b v
    · by_cases h : a (u+v) = b (u+v)
      · simp [errors,miss,hu,hv,h]
      · simp only [errors, miss, hu, hv, if_neg h]
        split_ifs <;> norm_num
    · have h : miss (a v) (b v) = 1 := if_neg hv
      have h' : errors a u v ≤ errors b u v + 1 := by
        unfold errors
        split_ifs <;> norm_num
      linarith [miss_nonneg (a u) (b u),miss_nonneg (a (u+v)) (b (u+v))]
  · have h : miss (a u) (b u) = 1 := if_neg hu
    have h' : errors a u v ≤ errors b u v + 1 := by
      unfold errors
      split_ifs <;> norm_num
    linarith [miss_nonneg (a v) (b v),miss_nonneg (a (u+v)) (b (u+v))]

omit [DecidableEq V] in
theorem error_lip (a b : V → ℝ) :
    e a ≤ e b + 3 * Sec4.Decode.dist a b := by
  let f := fun x => miss (a x) (b x)
  have sh (u : V) : ∑ v, f (u+v) = ∑ v, f v := Equiv.sum_comp (Equiv.addLeft u) f
  have aux : (∑ u, ∑ v, errors a u v) ≤ (∑ u, ∑ v, errors b u v) +
      3 * (∑ u, f u) * size V := by
    refine (sum_le_sum fun u _ => sum_le_sum fun v _ => point_lip a b u v).trans ?_
    change (∑ u, ∑ v, (errors b u v + f u + f v + f (u+v))) ≤ _
    simp only [sum_add_distrib, sh, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, size]
    exact le_of_eq (by ring)
  unfold e Sec4.Decode.dist
  rw [← mul_div_assoc, sq, ← div_div, ← div_div, ← add_div,
      div_le_div_iff_of_pos_right (size_pos V), div_add' _ _ _ (size_pos V).ne',
      div_le_div_iff_of_pos_right (size_pos V)]
  exact aux

omit [Nonempty L] in
lemma decoded_zero (hc : Characters c) (a : V → ℝ) : e (corrected c a) = 0 := by
  simp [e, errors, corrected_add c hc]

end Improve
