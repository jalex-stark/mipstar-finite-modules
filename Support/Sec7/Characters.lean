import Support.Sec7.Center
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! A finite-dimensional commutative complex C*-algebra has a partition
of its identity by point masses. We use the Gelfand transform from Mathlib.
The character space is discrete because it injects into a finite set
of algebra homomorphisms. -/
noncomputable section
open Finset WeakDual
namespace Sec7.Geometry
universe u

theorem finite_resolution (Z : Type u) [CommCStarAlgebra Z] [FiniteDimensional ℂ Z] :
    ∃ (α : Type u) (_ : Fintype α) (p : α → Z),
      (∀ a, p a ≠ 0) ∧ (∀ a, Proj (p a)) ∧
      (∀ a b, a ≠ b → p a * p b = 0) ∧
      (∑ a, p a) = 1 ∧
      ∀ z : Z, star z = z → ∀ a, ∃ r : ℂ, star r = r ∧ p a * z = r • p a := by
  classical
  let α := characterSpace ℂ Z
  have hinj : Function.Injective (fun a : α => CharacterSpace.toAlgHom a) := by
    intro a b he
    exact Subtype.ext (ContinuousLinearMap.ext fun z =>
      congrArg (fun f : Z →ₐ[ℂ] ℂ => f z) he)
  letI : Finite α := Finite.of_injective _ hinj
  letI : Fintype α := Fintype.ofFinite α
  let e := gelfandStarTransform Z
  have einj : Function.Injective e := e.injective
  let f (a : α) : C(α, ℂ) := ⟨fun b => if b = a then 1 else 0, continuous_of_discreteTopology⟩
  let p (a : α) := e.symm (f a)
  have he (a b : α) : e (p a) b = if b = a then 1 else 0 := by
    rw [show e (p a) = f a from e.apply_symm_apply _]
    rfl
  refine ⟨α, inferInstance, p, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hx := he a a
    rw [ha, map_zero] at hx
    simp at hx
  · intro a
    constructor
    · apply einj
      ext b
      rw [map_star, ContinuousMap.star_apply, he]
      split <;> simp
    · apply einj
      ext b
      rw [map_mul, ContinuousMap.mul_apply, he]
      split <;> simp
  · intro a b hab
    apply einj
    ext c
    rw [map_mul, map_zero, ContinuousMap.mul_apply, he, he]
    by_cases h : c = a
    · subst c; simp [hab]
    · simp [h]
  · apply einj
    ext b
    rw [map_sum, map_one, ContinuousMap.sum_apply]
    simp [he]
  · intro z hz a
    refine ⟨e z a, ?_, ?_⟩
    · rw [← ContinuousMap.star_apply, ← map_star, hz]
    · apply einj
      ext b
      rw [map_mul, map_smul, ContinuousMap.mul_apply, ContinuousMap.smul_apply, he]
      by_cases h : b = a <;> simp [h]

end Sec7.Geometry
