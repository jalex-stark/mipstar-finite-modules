/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixInternalWOTIdentification.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import Internality.MatrixInternalTraceDensity
public import Internality.MatrixRestrictedTraceSet

/-!
# Internal matrix subalgebras are weak operator closed

For natural number indices and an ultrafilter finer than `atTop`, the
bounded internal approximations have an internal diagonal representative.
The separating identity vector identifies its operator with the limit.
The conclusion concerns the actual image of the coordinate subalgebras,
without assuming that their vectors are dense in the whole trace Hilbert space.
-/

@[expose] public section
namespace MIPStar.Connes.AltInternality

unseal ContinuousLinearMapWOT

open Filter
open scoped Topology

variable (dims : Nat → Nat)
  (S : (n : Nat) → StarSubalgebra ℂ (CMatrix (dims n)))
  (hd : ∀ n, 0 < dims n) (U : Ultrafilter Nat)

theorem matrixInternal_selfAdjoint_vector_mem_traceBall (hU : (U : Filter Nat) ≤ atTop)
    (T : MatrixFiniteOperatorAlgebra dims hd U) (hT : IsSelfAdjoint T)
    (hmem : wotOfCLM T.val ∈ (wotClosure (matrixInternalWOTAlgebra dims S hd U)))
    (K : ℝ) (hK : 0 ≤ K) (hbound : ‖T‖ ≤ K) :
    matrixFiniteVector dims hd U T ∈
      matrixRestrictedTraceSet dims hd U (fun n => (S n : Set (CMatrix (dims n)))) K := by
  rw [← (matrixInternalTraceBall_isClosed dims hd U hU S K hK).closure_eq]
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨B, hS, _, hB, hdist⟩ := matrixInternal_selfAdjoint_bounded_trace_approximation
    dims S hd U T hT hmem K hK hbound ε hε
  exact ⟨matrixHilbertEmbedding dims hd U (matrixQuotientMk dims (U : Filter Nat) B),
    ⟨B, hS, hB, rfl⟩, by simpa only [dist_comm] using hdist⟩

theorem matrixInternal_selfAdjoint_has_preimage (hU : (U : Filter Nat) ≤ atTop)
    (T : MatrixFiniteOperatorAlgebra dims hd U) (hT : IsSelfAdjoint T)
    (hmem : wotOfCLM T.val ∈ (wotClosure (matrixInternalWOTAlgebra dims S hd U))) :
    ∃ x ∈ matrixInternalQuotient dims S (U : Filter Nat), matrixFiniteEmbedding dims hd U x = T := by
  obtain ⟨B, hS, _, hB⟩ := matrixInternal_selfAdjoint_vector_mem_traceBall dims S hd U hU
    T hT hmem ‖T‖ (norm_nonneg _) le_rfl
  refine ⟨matrixQuotientMk dims (U : Filter Nat) B, ⟨B, hS, rfl⟩, ?_⟩
  apply matrixFiniteVector_injective dims hd U
  rw [matrixFiniteVector_embedding]
  exact hB

private theorem map_complex_decomposition {R S : Type*} [Ring R] [Ring S]
    [Algebra ℂ R] [Algebra ℂ S] [StarRing R] [StarRing S] (φ : R →⋆ₐ[ℂ] S) (x y : R) :
    φ (x + Complex.I • y) = φ x + Complex.I • φ y := by
  rw [map_add, map_smul]

set_option maxHeartbeats 500000 in
theorem matrixInternal_has_preimage (hU : (U : Filter Nat) ≤ atTop)
    (T : MatrixFiniteOperatorAlgebra dims hd U)
    (hmem : wotOfCLM T.val ∈ (wotClosure (matrixInternalWOTAlgebra dims S hd U))) :
    ∃ x ∈ matrixInternalQuotient dims S (U : Filter Nat), matrixFiniteEmbedding dims hd U x = T := by
  let C : StarSubalgebra ℂ (MatrixFiniteOperatorAlgebra dims hd U) := StarSubalgebra.comap
    ((matrixOperatorToWOT dims hd U).comp (matrixOperatorAlgebra dims hd U).subtype)
    (wotClosure (matrixInternalWOTAlgebra dims S hd U))
  have ha : T ∈ C := hmem
  have hre : wotOfCLM (realPart T : MatrixFiniteOperatorAlgebra dims hd U).val ∈
      (wotClosure (matrixInternalWOTAlgebra dims S hd U)) := by
    change (realPart T : MatrixFiniteOperatorAlgebra dims hd U) ∈ C
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact C.smul_mem (C.add_mem ha (C.star_mem' ha)) _
  have him : wotOfCLM (imaginaryPart T : MatrixFiniteOperatorAlgebra dims hd U).val ∈
      (wotClosure (matrixInternalWOTAlgebra dims S hd U)) := by
    change (imaginaryPart T : MatrixFiniteOperatorAlgebra dims hd U) ∈ C
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact C.smul_mem (C.smul_mem (C.sub_mem ha (C.star_mem' ha)) _) _
  obtain ⟨x, hx, hxe⟩ := matrixInternal_selfAdjoint_has_preimage dims S hd U hU
    (realPart T) (realPart T).property hre
  obtain ⟨y, hy, hye⟩ := matrixInternal_selfAdjoint_has_preimage dims S hd U hU
    (imaginaryPart T) (imaginaryPart T).property him
  refine ⟨x + Complex.I • y,
    (matrixInternalQuotient dims S (U : Filter Nat)).add_mem hx
      ((matrixInternalQuotient dims S (U : Filter Nat)).smul_mem hy Complex.I), ?_⟩
  rw [map_complex_decomposition, hxe, hye, realPart_add_I_smul_imaginaryPart]

theorem matrixInternalWOTAlgebra_closure_eq (hU : (U : Filter Nat) ≤ atTop) :
    (wotClosure (matrixInternalWOTAlgebra dims S hd U)) = matrixInternalWOTAlgebra dims S hd U := by
  apply le_antisymm ?_ (le_wotClosure _)
  intro T hT
  let a : MatrixFiniteOperatorAlgebra dims hd U :=
    ⟨(wotToCLM T), matrixInternalWOTAlgebra_closure_le dims S hd U hT⟩
  obtain ⟨x, hx, hxa⟩ := matrixInternal_has_preimage dims S hd U hU a hT
  exact ⟨x, hx, congrArg (fun R : MatrixFiniteOperatorAlgebra dims hd U =>
    wotOfCLM R.val) hxa⟩

theorem matrixInternalWOTAlgebra_isClosed (hU : (U : Filter Nat) ≤ atTop) :
    IsClosed (matrixInternalWOTAlgebra dims S hd U :
      Set (MatrixTraceHilbert dims hd U →WOT[ℂ] MatrixTraceHilbert dims hd U)) := by
  rw [← matrixInternalWOTAlgebra_closure_eq dims S hd U hU]
  exact isClosed_wotClosure _

noncomputable def matrixInternalWOTClosureEmbedding :
    matrixInternalQuotient dims S (U : Filter Nat) →⋆ₐ[ℂ]
      (wotClosure (matrixInternalWOTAlgebra dims S hd U)) :=
  ((matrixLeftWOTRepresentation dims hd U).comp
    (matrixInternalQuotient dims S (U : Filter Nat)).subtype).codRestrict _
      (fun x => le_wotClosure _ ⟨x.val, x.property, rfl⟩)

theorem matrixInternalWOTClosureEmbedding_injective :
    Function.Injective (matrixInternalWOTClosureEmbedding dims S hd U) := by
  intro x y h
  apply Subtype.ext
  apply matrixLeftRepresentation_injective dims hd U
  exact congrArg (fun R : (wotClosure (matrixInternalWOTAlgebra dims S hd U)) => (wotToCLM R.val)) h

theorem matrixInternalWOTClosureEmbedding_surjective (hU : (U : Filter Nat) ≤ atTop) :
    Function.Surjective (matrixInternalWOTClosureEmbedding dims S hd U) := by
  intro T
  have hT := (matrixInternalWOTAlgebra_closure_eq dims S hd U hU).le T.property
  obtain ⟨x, hx, hxe⟩ := hT
  exact ⟨⟨x, hx⟩, Subtype.ext hxe⟩

noncomputable def matrixInternalWOTEquiv (hU : (U : Filter Nat) ≤ atTop) :
    matrixInternalQuotient dims S (U : Filter Nat) ≃⋆ₐ[ℂ]
      (wotClosure (matrixInternalWOTAlgebra dims S hd U)) :=
  StarAlgEquiv.ofBijective (matrixInternalWOTClosureEmbedding dims S hd U)
    ⟨matrixInternalWOTClosureEmbedding_injective dims S hd U,
      matrixInternalWOTClosureEmbedding_surjective dims S hd U hU⟩

theorem matrixInternalWOTAlgebra_hyperfilter_isClosed :
    IsClosed (matrixInternalWOTAlgebra dims S hd (hyperfilter Nat) :
      Set (MatrixTraceHilbert dims hd (hyperfilter Nat) →WOT[ℂ]
        MatrixTraceHilbert dims hd (hyperfilter Nat))) :=
  matrixInternalWOTAlgebra_isClosed dims S hd (hyperfilter Nat) Nat.hyperfilter_le_atTop

end MIPStar.Connes.AltInternality
