import Support.Sec7.FromCertificate
import Internality.MatrixALTInternality

/-! Match Section 7's normalized trace and contraction predicate to the
Gao–Yu–Zhi port of ALT. The repeated-column test works in every dimension. -/
noncomputable section
namespace AuxLift
open Filter Topology Finset Sec7 Sec7.Geometry MIPStar.Connes.AltInternality

variable {d : ℕ}

lemma hs_sq (x : CMatrix d) :
    (matrixTrace (Fin d)).Q x = hsNorm x ^ 2 := by
  rw [Q_frob,Fintype.card_fin,hsNorm,div_pow,Real.sq_sqrt (by positivity)]

lemma ball_of_norm {x : CMatrix d} (hx : matrixOpNorm x ≤ 1) : Ball x := by
  intro y
  rw [hs_sq,hs_sq]
  apply pow_le_pow_left₀ (hsNorm_nonneg _)
  exact (hsNorm_mul_le_left x y).trans (mul_le_of_le_one_left (hsNorm_nonneg _) hx)

def cols (v : EuclideanSpace ℂ (Fin d)) : CMatrix d := Matrix.of (fun i _ => v i)

variable [NeZero d]

lemma test_cols (v : EuclideanSpace ℂ (Fin d)) :
    (matrixTrace (Fin d)).Q (cols v) = ‖v‖^2 := by
  rw [hs_sq,hsNorm_sq,Finset.sum_comm]
  simp only [cols,Matrix.of_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    EuclideanSpace.norm_sq_eq]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))

lemma norm_of_ball {x : CMatrix d} (hx : Ball x) : matrixOpNorm x ≤ 1 := by
  rw [matrixOpNorm,Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have h := hx (cols v)
  have a : x * cols v = cols (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Fin d) x v) := by ext i j; rfl
  rw [a,test_cols,test_cols] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

omit [NeZero d] in
lemma smul_sq (c : ℂ) (x : CMatrix d) :
    (matrixTrace (Fin d)).Q (c • x) = ‖c‖^2 * (matrixTrace (Fin d)).Q x := by
  rw [hs_sq,hsNorm_smul,mul_pow,hs_sq]

variable {S : Type} [Fintype S]

omit [NeZero d] in
lemma smul_cost (g : S → CMatrix d) (c : ℂ) (x : CMatrix d) :
    cost (matrixTrace (Fin d)) g (c • x) = ‖c‖^2 * cost (matrixTrace (Fin d)) g x := by
  simp only [cost,bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,smul_sq,Finset.mul_sum]

def tuple (g : S → CMatrix d) (hg : ∀ j, Un (g j)) :
    Fin (Fintype.card S) → UnitaryMatrix d := fun i =>
  let j := (Fintype.equivFin S).symm i
  ⟨g j,(hg j).left,(hg j).right⟩

omit [NeZero d] in
lemma energy (g : S → CMatrix d) (hg : ∀ j, Un (g j)) (x : CMatrix d) :
    matrixCoordinateEnergy (tuple g hg) x =
      lazyMarkovWeight (Fintype.card S) * cost (matrixTrace (Fin d)) g x := by
  unfold matrixCoordinateEnergy cost
  congr 1
  rw [← Equiv.sum_comp (Fintype.equivFin S).symm
    (fun s => (matrixTrace (Fin d)).Q (bracket x (g s)))]
  refine sum_congr rfl fun j _ => ?_
  rw [bracket, Tr.Q_sub_swap,hs_sq]
  rfl

end AuxLift
