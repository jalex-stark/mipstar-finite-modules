import Support.SosCompare
import Support.SosCertificate

/-! The symmetric lazy Laplacian is the mean of elementary squared
displacements, divided by four. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate Finset
variable {I S G : Type} [Group G]

lemma U_isom (x : G) (a : GA G) : sqr (U x*a) = sqr a := by
  rw [sqr,adj_mul,adj_U,mul_assoc,← mul_assoc (U x⁻¹),U_mul,inv_mul_cancel,U_one,one_mul]
  rfl

def energy (x : G) := sqr (1-U x)
lemma energy_def (x : G) : energy x = (1-U x) + (1-U x⁻¹) := by
  rw [energy,sqr,adj_sub,adj_one,adj_U,sub_mul,one_mul,mul_sub,mul_one,U_mul,inv_mul_cancel,U_one]
  abel

lemma energy_self (x : G) : adj (energy x) = energy x := by
  rw [energy_def,adj_add,adj_sub,adj_one,adj_U,adj_sub,adj_one,adj_U,inv_inv,add_comm]

lemma energy_top (x : G) : energy x ≼ₛ (4:ℝ) • (1:GA G) := by
  rw [Below,energy_def]
  convert sqr_pos (1+U x) using 1
  rw [sqr,adj_add,adj_one,adj_U,add_mul,one_mul,mul_add,mul_one,U_mul,inv_mul_cancel,U_one]
  module

variable [Fintype I]
def mass (x : I → G) := ∑ i, energy (x i)
def walk (x : I → G) := (4*(Fintype.card I : ℝ))⁻¹ • mass x

lemma mass_pos (x : I → G) : Pos (mass x) := pos_sum _ (fun _ => sqr_pos _)
lemma walk_pos (x : I → G) : Pos (walk x) := (mass_pos x).smul (by positivity)
lemma walk_self (x : I → G) : adj (walk x) = walk x := by
  simp only [walk,mass,adj_smul,adj_sum,energy_self]

lemma walk_top [Nonempty I] (x : I → G) : Pos (1 - walk x) := by
  have h := sum_below _ _ (fun i => energy_top (x i))
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_comm (Fintype.card I : ℝ)] at h
  have a := h.smul (by positivity : 0 ≤ (4*(Fintype.card I : ℝ))⁻¹)
  rw [inv_smul_smul₀ (by positivity : 4*(Fintype.card I : ℝ) ≠ 0)] at a
  exact a

lemma walk_symmetric (x : I → G) (σ : Equiv.Perm I) (hs : ∀ i, x (σ i) = (x i)⁻¹) :
    walk x = factor I • ∑ i, (1-U (x i)) := by
  have he := Equiv.sum_comp σ (fun i => 1-U (x i))
  simp only [hs] at he
  simp only [walk,mass,energy_def,sum_add_distrib,he,factor]
  rw [← two_smul ℝ,smul_smul]
  congr 1
  rw [mul_inv,mul_inv]
  ring

lemma push_walk (R : Set (FreeGroup S)) (u : I → FreeGroup S)
    (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹) :
    push R (lazyD u) = walk (fun i => PresentedGroup.mk R (u i)) := by
  rw [walk_symmetric _ σ (by intro i; rw [hs,map_inv])]
  simp only [lazyD,map_smul,map_sum,map_sub,map_one,push_letter,factor]

lemma axis_walk {A K : Type} [Fintype A] [Nonempty A] [Field K] [Fintype K]
    (x : A → K → G) (add : ∀ i, Axis (x i)) :
    walk (Function.uncurry x) = factor A • ∑ i, (1-mean (x i)) := by
  simp only [walk,mass,Fintype.sum_prod_type,Function.uncurry,energy_def,sum_add_distrib,
    mean_row,inv_row _ (add _),← Finset.smul_sum,← add_smul,smul_smul,
    Fintype.card_prod,Nat.cast_mul]
  congr 1
  unfold factor
  field_simp
  norm_num

end RootSOS
