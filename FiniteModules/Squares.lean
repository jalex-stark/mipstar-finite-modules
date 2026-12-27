import FiniteModules.Tests

/-! Finite sums of hermitian squares in the *real* group algebra with the
exact involution and normalization used in the certificate transfer. -/
noncomputable section
namespace FiniteModules
open Sec7 Finset
variable {G H I J : Type} [Group G] [Group H]
abbrev GA (G : Type) [Group G] := MonoidAlgebra ℝ G

def dag : GA G →ₗ[ℝ] GA G := Finsupp.lmapDomain ℝ ℝ Inv.inv
def atom (g : G) : GA G := MonoidAlgebra.single g 1

@[simp] lemma atom_one : atom (1 : G) = 1 := rfl

@[simp] lemma atom_mul (g h : G) : atom g * atom h = atom (g*h) := by
  rw [atom,atom,MonoidAlgebra.single_mul_single,one_mul]
  rfl

@[simp] lemma dag_atom (g : G) : dag (atom g) = atom g⁻¹ := Finsupp.mapDomain_single

@[simp] lemma dag_one : dag (1 : GA G) = 1 := by
  rw [← atom_one,dag_atom,inv_one]

lemma dag_mul (x y : GA G) : dag (x*y) = dag y * dag x := by
  have hs (a : G) (b : ℝ) :
      dag (MonoidAlgebra.single a b) = MonoidAlgebra.single a⁻¹ b := Finsupp.mapDomain_single
  induction x using Finsupp.induction_linear with
  | zero => rw [zero_mul,map_zero,mul_zero]
  | add x z hx hz => rw [add_mul,map_add,hx,hz,map_add,mul_add]
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => rw [mul_zero,map_zero,zero_mul]
    | add y z hy hz => rw [mul_add,map_add,hy,hz,map_add,add_mul]
    | single h b =>
      change dag (MonoidAlgebra.single g a * MonoidAlgebra.single h b) =
        dag (MonoidAlgebra.single h b) * dag (MonoidAlgebra.single g a)
      rw [MonoidAlgebra.single_mul_single,hs,hs,hs,MonoidAlgebra.single_mul_single,
        mul_inv_rev,mul_comm a]

def Squares (x : GA G) : Prop :=
  ∃ r : ℕ, ∃ z : Fin r → GA G, x = ∑ j, dag (z j) * z j

namespace Squares
variable {x y : GA G}

theorem of_sum [Fintype I] (z : I → GA G) : Squares (∑ j, dag (z j) * z j) := by
  let e := (Fintype.equivFin I).symm
  exact ⟨_, fun j => z (e j), (Equiv.sum_comp e (fun i => dag (z i) * z i)).symm⟩

theorem zero : Squares (0 : GA G) :=
  ⟨0,fun _ => 0, by simp⟩

theorem single (x : GA G) : Squares (dag x * x) :=
  ⟨1,fun _ => x,by simp⟩

theorem add (hx : Squares x) (hy : Squares y) : Squares (x+y) := by
  obtain ⟨r,z,rfl⟩ := hx
  obtain ⟨s,w,rfl⟩ := hy
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using of_sum (Sum.elim z w)

theorem sum {f : I → GA G} (s : Finset I) (h : ∀ i ∈ s, Squares (f i)) :
    Squares (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem scale (hx : Squares x) (a : ℝ) : Squares ((a*a) • x) := by
  obtain ⟨r,z,rfl⟩ := hx
  refine ⟨r,fun j => a • z j,?_⟩
  rw [Finset.smul_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem smul (hx : Squares x) {a : ℝ} (ha : 0 ≤ a) : Squares (a • x) := by
  simpa only [Real.mul_self_sqrt ha] using hx.scale (Real.sqrt a)

def push (φ : G →* H) : GA G →ₐ[ℝ] GA H := MonoidAlgebra.mapDomainAlgHom ℝ ℝ φ

lemma push_dag (φ : G →* H) (x : GA G) : push φ (dag x) = dag (push φ x) := by
  change Finsupp.mapDomain φ (Finsupp.mapDomain Inv.inv x) =
    Finsupp.mapDomain Inv.inv (Finsupp.mapDomain φ x)
  have he : (φ : G → H) ∘ Inv.inv = Inv.inv ∘ (φ : G → H) := funext (map_inv φ)
  rw [← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp,he]

lemma push_atom (φ : G →* H) (g : G) : push φ (atom g) = atom (φ g) :=
  Finsupp.mapDomain_single

theorem map (hx : Squares x) (φ : G →* H) : Squares (push φ x) := by
  obtain ⟨r,z,rfl⟩ := hx
  exact ⟨r,fun j => push φ (z j), by simp only [map_sum,map_mul,push_dag]⟩

theorem rescale {d : GA G} {k : ℝ} (h : Squares (d*d - k • d)) (a : ℝ) :
    Squares ((a • d) * (a • d) - (a*k) • (a • d)) := by
  have hs := h.scale a
  rwa [smul_sub,← smul_smul a a,← mul_smul_comm,← smul_mul_assoc,
    smul_smul,show a*a*k = a*k*a by ring,← smul_smul] at hs

end Squares

open Squares
variable {R : Set (FreeGroup I)}

theorem signed_laplacian [Fintype J] (g : J ⊕ J → FreeGroup I)
    (f : J → PresentedGroup R)
    (pos : ∀ i, PresentedGroup.mk R (g (.inl i)) = f i)
    (neg : ∀ i, PresentedGroup.mk R (g (.inr i)) = f i) :
    Certificate.push R (Certificate.lazyD g) =
      (Fintype.card (J ⊕ J) : ℝ)⁻¹ • ∑ i, (1 - atom (f i)) := by
  change push (PresentedGroup.mk R)
    ((2 * (Fintype.card (J ⊕ J) : ℝ))⁻¹ • ∑ i, (1 - atom (g i))) = _
  simp only [map_smul,map_add,map_sum,map_sub,map_one,push_atom,Fintype.sum_sum_type,pos,neg]
  rw [← two_smul ℝ,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by norm_num),mul_one]

end FiniteModules
