import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Binary blocks from a finite extension. Artin independence gives an
automorphism basis for binary-linear endomorphisms over the extension
field. In arbitrary binary coordinates this yields one axis per automorphism. -/
noncomputable section
namespace RootFrob
open Module

abbrev Aut (K : Type) [Field K] [Algebra (ZMod 2) K] := K ≃ₐ[ZMod 2] K

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
    (b : Basis (Fin k) (ZMod 2) K)

def op (σ : Aut K) : K →ₗ[ZMod 2] K := σ.toAlgHom.toLinearMap

def block (σ : Aut K) : K →ₗ[ZMod 2] Matrix (Fin k) (Fin k) (ZMod 2) where
  toFun a := LinearMap.toMatrix b b (a • op σ)
  map_add' a c := by rw [add_smul,map_add]
  map_smul' a c := by rw [smul_assoc,map_smul]; rfl

theorem block_apply (σ : Aut K) (a : K) (i j : Fin k) :
    block b σ a i j = b.repr (a * σ (b j)) i :=
  LinearMap.toMatrix_apply b b (a • op σ) i j

theorem block_mul (σ τ : Aut K) (a c : K) :
    block b σ a * block b τ c = block b (σ * τ) (a * σ c) := by
  change LinearMap.toMatrix b b (a • op σ) * LinearMap.toMatrix b b (c • op τ) =
    LinearMap.toMatrix b b ((a * σ c) • op (σ * τ))
  rw [← LinearMap.toMatrix_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change a * σ (c * τ x) = (a * σ c) * σ (τ x)
  rw [map_mul,mul_assoc]

theorem block_one : block b 1 1 = 1 := by
  change LinearMap.toMatrix b b ((1 : K) • op 1) = 1
  rw [one_smul]
  exact LinearMap.toMatrix_one b

variable (K)

theorem independent : LinearIndependent K (op (K := K)) :=
  (linearIndependent_algHom_toLinearMap (ZMod 2) K K).comp
    (fun σ : Aut K => σ.toAlgHom) AlgEquiv.coe_algHom_injective

variable [Fintype K]

theorem card : Fintype.card (Aut K) = finrank (ZMod 2) K :=
  Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank (ZMod 2) K)

def autBasis : Basis (Aut K) K (K →ₗ[ZMod 2] K) :=
  basisOfLinearIndependentOfCardEqFinrank (independent K)
    ((card K).trans (Module.finrank_linearMap_self (ZMod 2) K K).symm)

variable {K}

include b in
theorem card_eq : Fintype.card (Aut K) = k := by
  rw [card,finrank_eq_card_basis b,Fintype.card_fin]

theorem decompose (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∃ a : Aut K → K, ∑ σ, block b σ (a σ) = M := by
  let f := Matrix.toLin b b M
  refine ⟨fun σ => (autBasis K).repr f σ,?_⟩
  have h := (autBasis K).sum_repr f
  rw [show ⇑(autBasis K) = op from coe_basisOfLinearIndependentOfCardEqFinrank _ _] at h
  have e := congrArg (LinearMap.toMatrix b b) h
  rw [map_sum] at e
  exact e.trans (LinearMap.toMatrix_toLin b b M)

end RootFrob
