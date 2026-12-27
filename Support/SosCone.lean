import Support.SosPair
import Mathlib.Tactic.Module

/-! The real group-algebra cone in the normalization used by Sec7. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate Finset
variable {G : Type} [Group G]
abbrev GA (G : Type) [Group G] := MonoidAlgebra ℝ G
def U (x : G) : GA G := MonoidAlgebra.single x 1

@[simp] lemma U_mul (x y : G) : U x * U y = U (x * y) := by simp [U]
@[simp] lemma U_one : U (1 : G) = 1 := by rw [U,MonoidAlgebra.one_def]
@[simp] lemma adj_U (x : G) : adj (U x) = U x⁻¹ := Finsupp.mapDomain_single

def reverseAlg : GA G →ₗ[ℝ] GA G := Finsupp.lmapDomain ℝ ℝ Inv.inv

@[simp] lemma adj_one : adj (1 : GA G) = 1 := by rw [← U_one,adj_U,inv_one]
@[simp] lemma adj_add (x y : GA G) : adj (x+y) = adj x + adj y := map_add reverseAlg x y
@[simp] lemma adj_sub (x y : GA G) : adj (x-y) = adj x - adj y := map_sub reverseAlg x y
@[simp] lemma adj_smul (c : ℝ) (x : GA G) : adj (c • x) = c • adj x :=
  map_smul reverseAlg c x
@[simp] lemma adj_sum {I : Type} [Fintype I] (x : I → GA G) :
    adj (∑ i, x i) = ∑ i, adj (x i) := map_sum reverseAlg _ _
@[simp] lemma adj_mul (x y : GA G) : adj (x*y) = adj y * adj x := by
  induction x using MonoidAlgebra.induction_on with
  | hM g =>
    change adj (U g * y) = adj y * adj (U g)
    induction y using MonoidAlgebra.induction_on with
    | hM h => change adj (U g * U h) = adj (U h) * adj (U g); simp
    | hadd x y a b => rw [mul_add,adj_add,a,b,adj_add,add_mul]
    | hsmul r x a => rw [mul_smul_comm,adj_smul,a,adj_smul,smul_mul_assoc]
  | hadd x z a b => rw [add_mul,adj_add,a,b,adj_add,mul_add]
  | hsmul r x a => rw [smul_mul_assoc,adj_smul,a,adj_smul,mul_smul_comm]

def Pos (x : GA G) := ∃ (J : Type) (_ : Fintype J) (z : J → GA G), x = ∑ j, adj (z j) * z j

variable {x y : GA G} {s : ℝ}
lemma square (x : GA G) : Pos (adj x * x) :=
  ⟨Unit,inferInstance,fun _ => x,by simp⟩
lemma pos_zero : Pos (0 : GA G) := ⟨Empty,inferInstance,Empty.elim,by simp⟩

lemma Pos.add (a : Pos x) (b : Pos y) : Pos (x+y) := by
  obtain ⟨I,_,u,rfl⟩ := a
  obtain ⟨J,_,v,rfl⟩ := b
  refine ⟨I ⊕ J,inferInstance,Sum.elim u v,?_⟩
  rw [Fintype.sum_sum_type]; rfl

lemma Pos.smul (a : Pos x) (h : 0 ≤ s) : Pos (s • x) := by
  obtain ⟨I,_,u,rfl⟩ := a
  refine ⟨I,inferInstance,fun i => Real.sqrt s • u i,?_⟩
  simp only [Finset.smul_sum,adj_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
    Real.mul_self_sqrt h]

lemma Pos.unsmul (h : 0 < s) (a : Pos (s • x)) : Pos x := by
  simpa only [inv_smul_smul₀ h.ne'] using a.smul (inv_pos.mpr h).le

lemma Pos.conj (a : Pos x) (z : GA G) : Pos (adj z * x * z) := by
  obtain ⟨I,_,u,rfl⟩ := a
  refine ⟨I,inferInstance,fun i => u i * z,?_⟩
  simp only [Finset.mul_sum,Finset.sum_mul,adj_mul,mul_assoc]

lemma pos_sum {I : Type} [Fintype I] (x : I → GA G) (h : ∀ i, Pos (x i)) :
    Pos (∑ i, x i) := by
  classical
  suffices ∀ s : Finset I, Pos (∑ i ∈ s, x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact pos_zero
  | @insert i s hn ih => rw [sum_insert hn]; exact (h i).add ih

structure Proj (p : GA G) : Prop where
  symm : adj p = p
  idem : p*p = p

lemma Proj.pos (h : Proj x) : Pos x := by simpa only [h.symm,h.idem] using square x

lemma Proj.opp (h : Proj x) : Proj (1-x) := by
  exact ⟨by rw [adj_sub,adj_one,h.symm],by rw [sub_mul,one_mul,mul_sub,h.idem,mul_one,sub_self,sub_zero]⟩

lemma Proj.join (a : Proj x) (b : Proj y) (e : x*y = y*x) : Proj (x*y) := by
  exact ⟨by rw [adj_mul,b.symm,a.symm,e],by rw [← mul_assoc,mul_assoc x y x,← e,
    ← mul_assoc x x y,a.idem,mul_assoc,b.idem]⟩

end RootSOS
