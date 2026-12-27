import FiniteModules.Reindexed
import Support.LiftSpectral

/-! The exact unitary representative version of ALT follows from the
matrix L² reconstruction. No atTop gap is substituted for an ultrafilter
gap, and membership is proved in both directions for arbitrary bounded
lifts, including lifts whose operator norms exceed one. -/
noncomputable section
namespace FiniteModules.Internal
open Filter Topology Sec7 Sec7.Geometry AuxLift MIPStar.Connes.AltInternality

variable {d : ℕ → ℕ} [∀ i, NeZero (d i)]

omit [∀ i, NeZero (d i)] in
lemma from_bounded (A : BoundedMatrixSequence d) : Multiplier A.val := by
  obtain ⟨K,hK,bound⟩ := A.prop
  refine ⟨K^2,sq_nonneg _,fun i y => ?_⟩
  rw [hs_sq,hs_sq,← mul_pow]
  exact pow_le_pow_left₀ (hsNorm_nonneg _)
    ((hsNorm_mul_le_left _ _).trans
      (mul_le_mul_of_nonneg_right (bound i) (hsNorm_nonneg _))) _

lemma to_bounded (w : ∀ i, CMatrix (d i)) (hw : Multiplier w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, matrixOpNorm (w i) ≤ K := by
  obtain ⟨K,hK,bound⟩ := hw
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,fun i => ?_⟩
  rw [matrixOpNorm,Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg K)
  intro v
  have h := bound i (cols v)
  have e : w i * cols v =
      cols (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Fin (d i)) (w i) v) := by ext; rfl
  rw [e,test_cols,test_cols] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hK]
  exact h

set_option maxHeartbeats 1200000 in
theorem standard : Standard := by
  intro L hL d nd S fs ns g hg C hc gap
  obtain ⟨k,spec⟩ := spectral g hg L hc gap
  obtain ⟨A,_,he⟩ := exists_matrixALT_internal_relative_commutant d (U g hg)
    (hd d) L hL k spec
  refine ⟨A,fun x hx => ?_⟩
  let X : BoundedMatrixSequence d := ⟨x,1,zero_le_one,fun i => norm_of_ball (hx i)⟩
  have criterion := central g hg L X
  rw [he,mem_matrixInternalQuotient] at criterion
  constructor
  · intro small
    obtain ⟨Y,mem,eq⟩ := criterion.mpr small
    have lim := (matrixQuotientMk_eq_iff d (L : Filter ℕ) X Y).mp eq.symm
    refine ⟨Y.val,mem,from_bounded Y,?_⟩
    simp only [hs_sq]
    simpa only [zero_pow (by decide : 2 ≠ (0:ℕ))] using lim.pow 2
  · rintro ⟨w,mem,bound,lim⟩
    let Y : BoundedMatrixSequence d := ⟨w,to_bounded w bound⟩
    refine criterion.mp ⟨Y,mem,Eq.symm ?_⟩
    apply (matrixQuotientMk_eq_iff d (L : Filter ℕ) X Y).mpr
    simp only [hs_sq] at lim
    simpa only [Real.sqrt_sq (hsNorm_nonneg _),Real.sqrt_zero] using lim.sqrt

theorem alt : Published.ALT := of_standard standard

end FiniteModules.Internal
