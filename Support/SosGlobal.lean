import Support.SosSplit

/-! Sum of the local certificates over ordered pairs gives explicit
loss of (n−1)r from a list of n projections. -/
noncomputable section
namespace RootSOS
open Finset
variable {A G : Type} [Fintype A] [Group G]

def margin (A : Type) [Fintype A] (r : ℝ) := 1 - ((Fintype.card A : ℝ)-1)*r

lemma fee_sum (d : A → GA G) (r : ℝ) :
    (∑ i, ∑ j, fee r (d i) (d j)) =
      (∑ i, d i)*(∑ i, d i) + (∑ i, d i)*(∑ i, d i) +
      r • ((Fintype.card A : ℝ) • (∑ i, d i) + (Fintype.card A : ℝ) • (∑ i, d i)) := by
  simp only [fee,sum_add_distrib,← Finset.smul_sum,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [← Finset.mul_sum,← Finset.sum_mul]

lemma total (d : A → GA G) (r : ℝ) (hp : ∀ i, Proj (d i))
    (h : ∀ i j, i ≠ j → Pos (fee r (d i) (d j))) :
    Pos ((∑ i, d i)*(∑ i, d i) - margin A r • ∑ i, d i) := by
  classical
  have good (i j) : Pos (fee r (d i) (d j) - if i=j then fee r (d i) (d i) else 0) := by
    by_cases he : i=j
    · rw [if_pos he,he,sub_self]; exact pos_zero
    · rw [if_neg he,sub_zero]; exact h i j he
  have a := pos_sum _ (fun i => pos_sum _ (good i))
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte] at a
  rw [fee_sum] at a
  have diag : (∑ i, fee r (d i) (d i)) = (∑ i, d i) + (∑ i, d i) +
      r • ((∑ i, d i)+(∑ i, d i)) := by
    simp only [fee,(hp _).idem,sum_add_distrib,← Finset.smul_sum]
  rw [diag] at a
  apply Pos.unsmul (by norm_num : (0:ℝ) < 2)
  convert a using 1
  unfold margin
  module

end RootSOS
