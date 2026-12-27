import Support.SosMean
import Support.Sec7.Decompose

/-! The normalization works directly on the original signed free-group
alphabet. Half the walk is lazy, both generator signs are retained. -/
noncomputable section
namespace RootSOS
open Sec7 Sec7.Certificate Finset
variable {K G A : Type} [Field K] [Fintype K] [Group G] [Fintype A]

lemma mean_row (x : K → G) :
    (∑ a, (1-U (x a))) = (Fintype.card K : ℝ) • (1-mean x) := by
  rw [sum_sub_distrib,sum_const,card_univ,mean,smul_sub,
    smul_inv_smul₀ (by positivity : (Fintype.card K : ℝ) ≠ 0),Nat.cast_smul_eq_nsmul]

lemma inv_row (x : K → G) (a : Axis x) :
    (∑ b, (1-U ((x b)⁻¹))) = (Fintype.card K : ℝ) • (1-mean x) := by
  have h := congrArg adj (mean_row x)
  simp only [adj_sum,adj_sub,adj_one,adj_U,adj_smul,a.proj.symm] at h
  exact h

lemma push_letter {S : Type} (R : Set (FreeGroup S)) (u : FreeGroup S) :
    push R (MonoidAlgebra.single u 1) = U (PresentedGroup.mk R u) :=
  Finsupp.mapDomain_single

def factor (A : Type) [Fintype A] : ℝ := (2 * (Fintype.card A : ℝ))⁻¹

lemma normalize [Nonempty A] (R : Set (FreeGroup (A × K))) (x : A → K → PresentedGroup R)
    (defn : ∀ i a, PresentedGroup.mk R (FreeGroup.of (i,a)) = x i a)
    (add : ∀ i, Axis (x i)) :
    push R (lazyD (Decompose.signed (A × K))) = factor A • ∑ i, (1-mean (x i)) := by
  simp only [lazyD,Decompose.signed,map_smul,map_add,map_sum,map_sub,map_one,push_letter,
    Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,map_inv,defn,
    mean_row,inv_row _ (add _),← Finset.smul_sum,← add_smul,smul_smul,
    Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul]
  congr 1
  unfold factor
  have a : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have k : (Fintype.card K : ℝ) ≠ 0 := by positivity
  field_simp

end RootSOS
