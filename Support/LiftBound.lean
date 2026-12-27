import Support.LiftMatrix

/-! Expand the contraction gap to the full uniformly bounded sequence
algebra and translate vanishing costs to the relative commutant. -/
noncomputable section
namespace AuxLift
open Filter Topology Finset Sec7 Sec7.Geometry MIPStar.Connes.AltInternality

variable {d : ℕ → ℕ} [∀ i, NeZero (d i)] {S : Type} [Fintype S]
  (g : ∀ i, S → CMatrix (d i)) (hg : ∀ i j, Un (g i j))
  {C : ℝ} (L : Ultrafilter ℕ)
local notation "T" i => matrixTrace (Fin (d i))

theorem bounded {f : Filter ℕ} (gap : LimitGap f g C) (X : BoundedMatrixSequence d) :
    ∃ Y : BoundedMatrixSequence d,
      Tendsto (fun i => cost (T i) (g i) (Y.val i)) f (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f,
        (T i).Q (X.val i - Y.val i) ≤ ε + C * cost (T i) (g i) (X.val i) := by
  obtain ⟨K,hn,h⟩ := X.prop
  let a : ℂ := ↑(K + 1)
  have ha : ‖a‖ = K + 1 := by
    rw [show a = ((K+1 : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity)]
  have hp : 0 < ‖a‖ := ha.symm ▸ (by positivity : 0 < K + 1)
  let x := fun i => a⁻¹ • X.val i
  have small (i) : Ball (x i) := by
    apply ball_of_norm
    rw [matrixOpNorm_smul,norm_inv,inv_mul_le_iff₀ hp,mul_one,ha]
    exact (h i).trans (by linarith)
  obtain ⟨y,hy,hcost,hQ⟩ := gap x small
  let Y : BoundedMatrixSequence d :=
    ⟨fun i => a • y i,‖a‖,hp.le,fun i => by
      rw [matrixOpNorm_smul]
      exact mul_le_of_le_one_right hp.le (norm_of_ball (hy i))⟩
  refine ⟨Y,?_,?_⟩
  · simpa only [Y,smul_cost,mul_zero] using hcost.const_mul (‖a‖^2)
  intro ε he
  filter_upwards [hQ (ε/‖a‖^2) (by positivity)] with i hi
  have hmul := mul_le_mul_of_nonneg_left hi (sq_nonneg ‖a‖)
  have ax : a • x i = X.val i := smul_inv_smul₀ (norm_pos_iff.mp hp) _
  rw [← smul_sq,smul_sub,ax,mul_add,mul_div_cancel₀ _ (by positivity),
      mul_left_comm (‖a‖^2),← smul_cost,ax] at hmul
  exact hmul

variable [Nonempty S]

def U (i : ℕ) := tuple (g i) (hg i)

lemma hd (d : ℕ → ℕ) [∀ i, NeZero (d i)] (i : ℕ) : 0 < d i := NeZero.pos (d i)

omit [Nonempty S] in
theorem energy_limit (X : BoundedMatrixSequence d) :
    Tendsto (fun i => lazyMarkovWeight (Fintype.card S) * cost (T i) (g i) (X.val i))
      (L : Filter ℕ) (𝓝 (matrixMarkovEnergy d (U g hg) (hd d) L
         (matrixQuotientMk d (L : Filter ℕ) X))) := by
  simpa only [U,energy] using matrixCoordinateEnergy_tendsto d (U g hg) (hd d) L X

theorem central (X : BoundedMatrixSequence d) :
    matrixQuotientMk d (L : Filter ℕ) X ∈ matrixRelativeCommutant d (U g hg) (L : Filter ℕ) ↔
    Tendsto (fun i => cost (T i) (g i) (X.val i)) (L : Filter ℕ) (𝓝 0) := by
  rw [mem_matrixRelativeCommutant_iff,← matrixMarkovEnergy_eq_zero_iff d (U g hg) (hd d) L]
  have hv := energy_limit g hg L X
  constructor
  · intro he
    rw [he] at hv
    have p := lazyMarkovWeight_pos (Fintype.card S)
    simpa only [inv_mul_cancel_left₀ p.ne',mul_zero] using hv.const_mul (lazyMarkovWeight (Fintype.card S))⁻¹
  · intro he
    exact tendsto_nhds_unique hv (by simpa only [mul_zero] using he.const_mul (lazyMarkovWeight (Fintype.card S)))

end AuxLift
