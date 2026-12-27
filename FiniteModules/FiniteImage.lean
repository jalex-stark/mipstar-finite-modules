import FiniteModules.Elementary
import Mathlib.RingTheory.Flat.Basic

/-! Extend the detecting algebra of additive endomorphisms to a finite
algebra over the field fixed by the rank. Only the full word must survive. -/
noncomputable section
namespace FiniteModules.FiniteImage
open Sec5.Linearize
open scoped TensorProduct
variable {S O : Type} {eqs : O → List S × Option (List S)} {w : List S}

theorem extend (F : Type) [Field F] [Finite F] [Algebra K F]
    (det : ModuleDetected eqs w) :
    ∃ (B : Type) (_ : Ring B) (_ : Finite B) (_ : Algebra K B) (_ : Algebra F B)
      (φ : Presented eqs →+* B), φ (monomial eqs w) ≠ 0 := by
  obtain ⟨M,hM,am,mm,v,hv⟩ := det
  let A := AddMonoid.End M
  let ψ := Module.toAddMonoidEnd (Presented eqs) M
  have hn : ψ (monomial eqs w) ≠ 0 := by
    intro h
    exact hv (congrArg (fun f : AddMonoid.End M => f v) h)
  let f := ψ.comp (algebraMap K (Presented eqs))
  letI : Algebra K (AddMonoid.End M) := f.toAlgebra' (by
    intro c y
    rcases Improve.Bit.Binary.bit_cases c with rfl | rfl <;> simp)
  letI : Finite (AddMonoid.End M) :=
    Finite.of_injective (fun g : AddMonoid.End M => (g : M → M)) DFunLike.coe_injective
  letI : Module.Finite K (AddMonoid.End M) := Module.Finite.of_finite
  letI : Module.Finite K F := Module.Finite.of_finite
  let ι : A →ₐ[K] F ⊗[K] A := Algebra.TensorProduct.includeRight
  have hi : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K F).injective
  refine ⟨F ⊗[K] A,inferInstance,Module.finite_of_finite K,inferInstance,inferInstance,
    ι.toRingHom.comp ψ,?_⟩
  exact (map_ne_zero_iff ι hi).mpr hn

end FiniteModules.FiniteImage
