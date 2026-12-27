module

public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# The algebra of bounded operators with the weak operator topology

Compatibility for mathlib 4.28. The algebra structure is transported from CLMs
using the defining type copy. Separate continuity suffices for the closure
of a star subalgebra. Joint continuity of multiplication would be false.
-/

@[expose] public section
namespace MIPStar.Connes.AltInternality
noncomputable section

unseal ContinuousLinearMapWOT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Forget the WOT topology. -/
def wotToCLM (T : H →WOT[ℂ] H) : H →L[ℂ] H :=
  (ContinuousLinearMap.toWOT (RingHom.id ℂ) H H).symm T

/-- Equip an operator with the WOT topology. -/
def wotOfCLM (T : H →L[ℂ] H) : H →WOT[ℂ] H :=
  ContinuousLinearMap.toWOT (RingHom.id ℂ) H H T

theorem wotToCLM_injective : Function.Injective (wotToCLM (H := H)) :=
  (ContinuousLinearMap.toWOT (RingHom.id ℂ) H H).symm.injective

theorem wotToCLM_apply (T : H →WOT[ℂ] H) (x : H) : wotToCLM T x = T x := rfl

/-- Matrix coefficients of norm-continuous operator families are continuous. -/
theorem continuous_wotOfCLM : Continuous (wotOfCLM (H := H)) := by
  apply ContinuousLinearMapWOT.continuous_of_dual_apply_continuous
  intro x y
  change Continuous (fun T : H →L[ℂ] H => y (T x))
  exact y.continuous.comp (continuous_id.clm_apply continuous_const)

scoped instance wotRing : Ring (H →WOT[ℂ] H) :=
  inferInstanceAs (Ring (H →L[ℂ] H))

scoped instance wotAlgebra : Algebra ℂ (H →WOT[ℂ] H) :=
  inferInstanceAs (Algebra ℂ (H →L[ℂ] H))

/-- Operator multiplication on the WOT copy. -/
theorem wotMul_apply (S T : H →WOT[ℂ] H) (x : H) : (S * T) x = S (T x) := rfl

/-- The type copy preserves multiplication, identity and scalar action. -/
def wotAlgEquiv : (H →WOT[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H) where
  toFun := wotToCLM
  invFun := wotOfCLM
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem wotContinuousMulConst (T : H →WOT[ℂ] H) :
    Continuous (fun S : H →WOT[ℂ] H => S * T) := by
  apply ContinuousLinearMapWOT.continuous_of_dual_apply_continuous
  intro x y
  exact ContinuousLinearMapWOT.continuous_dual_apply (T x) y

theorem wotContinuousConstMul (T : H →WOT[ℂ] H) :
    Continuous (fun S : H →WOT[ℂ] H => T * S) := by
  apply ContinuousLinearMapWOT.continuous_of_dual_apply_continuous
  intro x y
  exact ContinuousLinearMapWOT.continuous_dual_apply x (y.comp (wotToCLM T))

theorem wotContinuousInner (x y : H) :
    Continuous (fun T : H →WOT[ℂ] H => inner ℂ y (T x)) :=
  ContinuousLinearMapWOT.continuous_dual_apply x (innerSL ℂ y)

variable [CompleteSpace H]

scoped instance wotStarRing : StarRing (H →WOT[ℂ] H) :=
  inferInstanceAs (StarRing (H →L[ℂ] H))

scoped instance wotStarModule : StarModule ℂ (H →WOT[ℂ] H) :=
  inferInstanceAs (StarModule ℂ (H →L[ℂ] H))

/-- The adjoint is WOT continuous, by conjugating matrix coefficients. -/
scoped instance wotContinuousStar : ContinuousStar (H →WOT[ℂ] H) where
  continuous_star := by
    apply ContinuousLinearMapWOT.continuous_of_dual_apply_continuous
    intro x y
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective y
    change Continuous (fun T : H →WOT[ℂ] H => inner ℂ v ((star (wotToCLM T)) x))
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      wotToCLM_apply]
    have hc := (wotContinuousInner v x).star
    change Continuous (fun T : H →WOT[ℂ] H => starRingEnd ℂ (inner ℂ x (T v))) at hc
    simpa only [inner_conj_symm] using hc

/-- Closure under multiplication follows by two applications of separate continuity. -/
def wotClosure (S : StarSubalgebra ℂ (H →WOT[ℂ] H)) : StarSubalgebra ℂ (H →WOT[ℂ] H) where
  carrier := closure (S : Set (H →WOT[ℂ] H))
  add_mem' ha hb := map_mem_closure₂ continuous_add ha hb (fun _ hx _ hy => S.add_mem hx hy)
  zero_mem' := subset_closure S.zero_mem
  one_mem' := subset_closure S.one_mem
  algebraMap_mem' c := subset_closure (S.algebraMap_mem c)
  mul_mem' {a b} ha hb := by
    refine (closure_minimal (t := {t | t * b ∈ closure (S : Set (H →WOT[ℂ] H))})
      ?_ (isClosed_closure.preimage (wotContinuousMulConst b))) ha
    intro t ht
    exact map_mem_closure (wotContinuousConstMul t) hb fun _ h => S.mul_mem ht h
  star_mem' ha := map_mem_closure continuous_star ha fun _ hx => S.star_mem' hx

theorem le_wotClosure (S : StarSubalgebra ℂ (H →WOT[ℂ] H)) : S ≤ wotClosure S :=
  subset_closure

theorem isClosed_wotClosure (S : StarSubalgebra ℂ (H →WOT[ℂ] H)) :
    IsClosed (wotClosure S : Set (H →WOT[ℂ] H)) := isClosed_closure

theorem wotClosure_minimal {S T : StarSubalgebra ℂ (H →WOT[ℂ] H)}
    (h : S ≤ T) (hT : IsClosed (T : Set (H →WOT[ℂ] H))) : wotClosure S ≤ T :=
  closure_minimal h hT

end
end MIPStar.Connes.AltInternality
