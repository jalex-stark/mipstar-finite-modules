import Support.Sec7.Certificate

/-! Projection of a certificate to a larger relation set. -/
noncomputable section
namespace RootTable
open Sec7 Sec7.Certificate
variable {S J : Type} {P R : Set (FreeGroup S)}

def project (h : P ⊆ R) : PresentedGroup P →* PresentedGroup R :=
  QuotientGroup.lift (Subgroup.normalClosure P) (PresentedGroup.mk R)
    (by
      apply Subgroup.normalClosure_le_normal
      exact fun _ hx => MonoidHom.mem_ker.mpr (PresentedGroup.one_of_mem (h hx)))

def applyPoly (h : P ⊆ R) :
    MonoidAlgebra ℝ (PresentedGroup P) →ₐ[ℝ] MonoidAlgebra ℝ (PresentedGroup R) :=
  MonoidAlgebra.mapDomainAlgHom ℝ ℝ (project h)

lemma push_poly (h : P ⊆ R) (z : MonoidAlgebra ℝ (FreeGroup S)) :
    applyPoly h (push P z) = push R z := by
  change Finsupp.mapDomain (project h) (Finsupp.mapDomain (PresentedGroup.mk P) z) = _
  rw [← Finsupp.mapDomain_comp]
  rfl

lemma push_star (h : P ⊆ R) (z : MonoidAlgebra ℝ (PresentedGroup P)) :
    applyPoly h (adj z) = adj (applyPoly h z) := by
  rw [← push_lift P z,← push_adj,push_poly,push_poly,push_adj]

theorem certificate (h : P ⊆ R) [Fintype J] {d : MonoidAlgebra ℝ (FreeGroup S)}
    {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup P)} (a : SOS P d κ z) :
    SOS R d κ (fun j => applyPoly h (z j)) := by
  unfold SOS at *
  have r := congrArg (applyPoly h) a
  simp only [map_sub,map_mul,map_smul,map_sum,push_star,push_poly] at r
  exact r

end RootTable
