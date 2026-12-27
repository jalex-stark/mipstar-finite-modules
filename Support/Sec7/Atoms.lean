import Support.Sec7.Characters

/-! Construct the center atoms of any unital complex matrix *-subalgebra.
Only this file uses the operator norm, to apply the unitary span theorem
and the Gelfand representation. -/
noncomputable section
open Finset
open scoped Matrix.Norms.L2Operator
namespace Sec7.Geometry
universe u
variable {n : Type u} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
variable (B : StarSubalgebra ℂ (Matrix n n ℂ))

def centerAlg : StarSubalgebra ℂ M := B ⊓ StarSubalgebra.centralizer ℂ (B : Set M)

lemma center_comm {x : M} (hx : x ∈ centerAlg B) (v : M) (hv : v ∈ B) :
    v*x = x*v := (StarSubalgebra.mem_centralizer_iff ℂ |>.mp hx.2 v hv).1

lemma fixed_comm {z : M} (hz : Fixed B z) (v : M) (hv : v ∈ B) :
    v*z = z*v := by
  letI : CStarAlgebra M := {}
  letI : IsClosed (B : Set M) := B.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  obtain ⟨a,c,h,_⟩ := CStarAlgebra.exists_sum_four_unitary (⟨v,hv⟩ : B)
  have e : v = ∑ i, c i • B.subtype (a i : B) := by
    simpa only [map_sum, map_smul, StarSubalgebra.subtype_apply] using congrArg B.subtype h
  rw [e, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hu : units B (B.subtype (a i : B)) := by
    refine ⟨(a i : B).property, ?_, ?_⟩
    · exact congrArg B.subtype (a i).property.1
    · exact congrArg B.subtype (a i).property.2
  rw [smul_mul_assoc, mul_smul_comm, hz _ hu]

lemma mem_center {z : M} (hz : z ∈ B) (hf : Fixed B z) : z ∈ centerAlg B := by
  refine ⟨hz, (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_⟩
  exact fun v hv => ⟨fixed_comm B hf v hv, fixed_comm B hf _ (star_mem hv)⟩

lemma positive_proj [Nonempty n] (p : M) (hp : Proj p) (hn : p ≠ 0) :
    0 < (matrixTrace n).τ p := by
  have h : 0 < (matrixTrace n).Q p := by
    apply lt_of_le_of_ne ((matrixTrace n).nn _)
    intro he
    apply hn
    apply mid_unique p 0
    · exact he.ge.trans ((matrixTrace n).nn _)
    · exact he.symm.trans (matrixTrace n).Q_zero.symm
  simpa only [Tr.Q, hp.symm, hp.sq] using h

/-- An internal matrix algebra supplies the entire atom table used by
the center estimate, including positivity, completeness and scalar action. -/
theorem exists_atoms [Nonempty n] :
    ∃ (α : Type u) (_ : Fintype α) (E : Resolution α M), Atoms B E := by
  let Z := centerAlg B
  letI : CStarAlgebra M := {}
  letI : IsClosed (Z : Set M) := Z.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  letI : FiniteDimensional ℂ Z :=
    inferInstanceAs (FiniteDimensional ℂ Z.toSubalgebra)
  letI : CommCStarAlgebra Z := {
    mul_comm := fun x y => Subtype.ext (center_comm B y.property x x.property.1) }
  obtain ⟨α, iα, p, hne, hp, ho, hs, hd⟩ := finite_resolution Z
  let E : Resolution α M := {
    p := fun a => Z.subtype (p a)
    proj := by
      intro a
      constructor
      · rw [← map_star, (hp a).symm]
      · rw [← map_mul, (hp a).sq]
    orth := by
      intro a b h
      rw [← map_mul, ho a b h, map_zero]
    total := by rw [← map_sum, hs, map_one] }
  refine ⟨α,iα,E,?_,?_,?_,?_⟩
  · intro a
    exact positive_proj _ (E.proj a) (fun h => hne a (Subtype.ext h))
  · intro a
    exact (p a).property.1
  · intro a v hv
    exact center_comm B (p a).property v hv.1
  · intro z hz hf hstar a
    let z' : Z := ⟨z,mem_center B hz hf⟩
    have h' : star z' = z' := Subtype.ext hstar
    obtain ⟨r,hr,ha⟩ := hd z' h' a
    obtain ⟨s,hsr⟩ := Complex.conj_eq_iff_real.mp hr
    subst r
    refine ⟨s, ?_⟩
    change Z.subtype (p a) * Z.subtype z' = s • Z.subtype (p a)
    rw [← map_mul, ha, map_smul, Complex.coe_smul]

end Sec7.Geometry
