import Support.SosRank

/-! Bounding a single generator costs a constant factor times
the mean of its axis, regardless of the size of the field. -/
noncomputable section
namespace RootSOS
open Finset
variable {G K A I : Type} [Group G] [Field K] [Fintype K] [Fintype A] [Fintype I]

lemma axis_energy {x : K → G} (add : Axis x) (a : K) :
    (Fintype.card K : ℝ) • energy (x a) ≼ₛ (4 : ℝ) • mass x := by
  have per (b : K) : energy (x a) ≼ₛ (2:ℝ) • energy (x (a-b)) + (2:ℝ) • energy (x b) := by
    have t := energy_mul (x (a-b)) (x b) 1
    rw [← add _ _,sub_add_cancel,one_smul,one_mul,one_add_one_eq_two] at t
    exact t
  have t := sum_below _ _ per
  have perm : (∑ b, energy (x (a-b))) = mass x := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp ((Equiv.neg K).trans (Equiv.addLeft a)) (fun b => energy (x b))
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,sum_add_distrib,
    ← Finset.smul_sum,← Finset.smul_sum,perm] at t
  apply Below.trans t
  apply Below.of_eq
  unfold mass
  module

omit [Field K] in
lemma row_energy (x : A → K → G) (i : A) : mass (x i) ≼ₛ mass (Function.uncurry x) := by
  classical
  have p := pos_sum (fun j => if i = j then (0:GA G) else mass (x j)) (by
    intro j; dsimp only; split
    · exact pos_zero
    · exact mass_pos _)
  have he (j) : (if i=j then (0:GA G) else mass (x j)) =
      mass (x j) - (if i=j then mass (x i) else 0) := by
    by_cases h : i = j <;> simp [h]
  simp only [he,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte] at p
  rw [Below,mass,Fintype.sum_prod_type]
  exact p

lemma axis_path (x : A → K → G) (add : ∀ i, Axis (x i)) (l : List (A × K)) :
    (Fintype.card K : ℝ) • energy (l.map (Function.uncurry x)).prod ≼ₛ
      (((l.length:ℝ)+1)^2 * 4) • mass (Function.uncurry x) := by
  induction l with
  | nil =>
    apply Below.trans (y:=0)
    · apply Below.of_eq; simp [energy,sqr]
    rw [Below,sub_zero]; exact (mass_pos _).smul (by positivity)
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    let a : ℝ := l.length+1
    have ha : 0 < a := by unfold a; positivity
    have ea := (axis_energy (add i.1) i.2).trans
      ((row_energy x i.1).smul (by norm_num : (0:ℝ) ≤ 4))
    apply Below.unsmul ha
    rw [smul_comm a]
    apply Below.trans ((energy_mul _ _ a).smul (by positivity))
    rw [smul_add,smul_comm (Fintype.card K : ℝ),smul_comm (Fintype.card K : ℝ)]
    apply Below.trans ((ea.smul (by positivity : 0 ≤ a*(a+1))).add
      (ih.smul (by positivity : 0 ≤ a+1)))
    apply Below.of_eq
    unfold a
    module

theorem wide_words [Nonempty A] [Nonempty I] (x : A → K → G) (add : ∀ i, Axis (x i))
    {y : I → G} {L : ℕ} (h : ∀ j, Reaches (Function.uncurry x) L (y j)) :
    walk y ≼ₛ (4 * penalty A L) • walk (Function.uncurry x) := by
  have line (j : I) : (Fintype.card K : ℝ) • energy (y j) ≼ₛ
      (((L:ℝ)+1)^2 * 4) • mass (Function.uncurry x) := by
    obtain ⟨l,le,e⟩ := h j
    rw [← e]
    apply Below.trans (axis_path x add l)
    apply (mass_pos _).mono
    gcongr
  have a := sum_below _ _ line
  rw [← Finset.smul_sum,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ] at a
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  have hi : 0 < (Fintype.card I : ℝ) := by positivity
  have ha : 0 < (Fintype.card A : ℝ) := by positivity
  apply Below.unsmul hk
  rw [walk,smul_comm (Fintype.card K : ℝ)]
  apply Below.trans (a.smul (by positivity : 0 ≤ (4*(Fintype.card I : ℝ))⁻¹))
  apply Below.of_eq
  rw [walk,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 1
  rw [penalty,Fintype.card_prod,Nat.cast_mul]
  field_simp

end RootSOS
