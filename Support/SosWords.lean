import Support.SosWalk

/-! Turn word lengths into an algebraic comparison of Laplacians.
Every letter is controlled by the full sum of displacements. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate Finset
variable {G I J : Type} [Group G]

lemma triangle (x y : GA G) (n : ℝ) :
    n • sqr (x+y) ≼ₛ (n*(n+1)) • sqr x + (n+1) • sqr y := by
  unfold Below
  convert sqr_pos (n • x-y) using 1
  simp only [sqr,adj_sub,adj_add,adj_smul,add_mul,mul_add,mul_sub,sub_mul,
    smul_mul_assoc,mul_smul_comm,smul_sub,smul_add]
  module

lemma energy_mul (x y : G) (n : ℝ) :
    n • energy (x*y) ≼ₛ (n*(n+1)) • energy x + (n+1) • energy y := by
  have h := triangle (1-U x) (U x*(1-U y)) n
  rw [U_isom,show 1-U x + U x*(1-U y) = 1-U (x*y) by
    rw [mul_sub,mul_one,U_mul]; abel] at h
  exact h

def Reaches (x : I → G) (L : ℕ) (g : G) :=
  ∃ l : List I, l.length ≤ L ∧ (l.map x).prod = g

variable [Fintype I] [Fintype J]
lemma letter (x : I → G) (i : I) : energy (x i) ≼ₛ mass x := by
  classical
  have p := pos_sum (fun j => if i = j then (0:GA G) else energy (x j)) (by
    intro j; dsimp only; split
    · exact pos_zero
    · exact sqr_pos _)
  have he (j) : (if i=j then (0:GA G) else energy (x j)) =
      energy (x j) - (if i=j then energy (x i) else 0) := by
    by_cases h : i = j <;> simp [h]
  simp only [he,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte] at p
  exact p

lemma path (x : I → G) (l : List I) :
    energy (l.map x).prod ≼ₛ (((l.length:ℝ)+1)^2) • mass x := by
  induction l with
  | nil =>
    apply Below.trans (y:=0)
    · apply Below.of_eq; simp [energy,sqr]
    rw [Below,sub_zero]; exact (mass_pos x).smul (sq_nonneg _)
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    let a : ℝ := l.length+1
    have ha : 0 < a := by unfold a; positivity
    apply Below.unsmul ha
    apply Below.trans (energy_mul _ _ a)
    apply Below.trans (((letter x i).smul (by positivity : 0 ≤ a*(a+1))).add
      (ih.smul (by positivity : 0 ≤ a+1)))
    apply Below.of_eq
    unfold a
    module

lemma Reaches.energy_le {x : I → G} {L : ℕ} {g : G} (h : Reaches x L g) :
    energy g ≼ₛ (((L:ℝ)+1)^2) • mass x := by
  obtain ⟨l,le,rfl⟩ := h
  apply Below.trans (path x l)
  apply (mass_pos x).mono
  gcongr

def penalty (I : Type) [Fintype I] (L : ℕ) := ((L:ℝ)+1)^2 * (Fintype.card I : ℝ)

lemma penalty_nn (I : Type) [Fintype I] (L : ℕ) : 0 ≤ penalty I L := by
  unfold penalty; positivity

theorem by_words [Nonempty I] [Nonempty J] {x : I → G} {y : J → G} {L : ℕ}
    (h : ∀ j, Reaches x L (y j)) : walk y ≼ₛ penalty I L • walk x := by
  have b := sum_below _ _ (fun j => (h j).energy_le)
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ] at b
  apply Below.trans (b.smul (by positivity : 0 ≤ (4*(Fintype.card J : ℝ))⁻¹))
  apply Below.of_eq
  rw [walk,smul_smul,smul_smul,smul_smul]
  congr 1
  unfold penalty
  have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hj : (Fintype.card J : ℝ) ≠ 0 := by positivity
  field_simp

end RootSOS
