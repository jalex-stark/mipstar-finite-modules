import Support.Sec7.Atoms

/-!
Uniformity over varying matrix sizes. The two external analytic inputs
are expressed on bounded families, modulo errors converging to zero along
a filter. No selection from a growing list of filter-large sets is made.
-/
noncomputable section
open Filter Topology
open scoped Matrix.Norms.Frobenius
namespace Sec7.Geometry
universe u v

section Finite
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {S : Type*} [Fintype S]
local notation "M" => Matrix n n ℂ
local notation "Q" => Tr.Q (matrixTrace n)

def Ball (x : M) : Prop := ∀ y, Q (x*y) ≤ Q y

lemma ball_one (x : M) (hx : Ball x) : Q x ≤ 1 := by
  have h := hx 1
  rw [mul_one, show Q 1 = 1 by simpa [Tr.Q] using matrixTrace_one n] at h
  exact h

omit [Nonempty n] in
lemma ball_zero : Ball (0 : M) := by
  intro y
  rw [zero_mul, Tr.Q_zero]
  exact (matrixTrace n).nn _

/-- Changing the lift of the target does not worsen the limiting constant. -/
lemma change_lift (x y z : M) (hx : Ball x) (hy : Ball y) :
    Q (x-z) ≤ Q (x-y) + (4 * Real.sqrt (Q (y-z)) + Q (y-z)) := by
  have hnorm (a : M) :
      Real.sqrt (Q a) = ‖a‖ / Real.sqrt (Fintype.card n:ℝ) := by
    rw [Q_frob, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have htri : Real.sqrt (Q (x-z)) ≤ Real.sqrt (Q (x-y)) + Real.sqrt (Q (y-z)) := by
    rw [hnorm, hnorm, hnorm, ← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub x y z)
      (Real.sqrt_nonneg _)
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).mpr htri
  simp only [add_sq, Real.sq_sqrt ((matrixTrace n).nn _)] at hsq
  have h2 : Real.sqrt (Q (x-y)) ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith [(matrixTrace n).minus x y, ball_one x hx, ball_one y hy]⟩
  linarith only [hsq, mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (Q (y-z)))]

variable (B : StarSubalgebra ℂ (Matrix n n ℂ)) (g : S → Matrix n n ℂ) (C : ℝ)

/-- Lower bounds on the excess of one witness over all approximants. -/
def excessSet : Set ℝ := {r | ∃ x : M, Ball x ∧
    ∀ w ∈ B, r + C * cost (matrixTrace n) g x ≤ Q (x-w)}

def slack := sSup (excessSet B g C)

omit [Nonempty n] in
lemma excess_zero : 0 ∈ excessSet B g C := by
  refine ⟨0, ball_zero, fun w _ => ?_⟩
  simpa [cost, bracket] using (matrixTrace n).nn (-w)

lemma bounded_excess (hC : 0 ≤ C) : BddAbove (excessSet B g C) := by
  refine ⟨1, ?_⟩
  rintro r ⟨x,hx,hr⟩
  have h := hr 0 (zero_mem B)
  rw [sub_zero] at h
  exact (le_add_of_nonneg_right (mul_nonneg hC (cost_nn (matrixTrace n) g x))).trans
    (h.trans (ball_one _ hx))

lemma slack_nonneg (hC : 0 ≤ C) : 0 ≤ slack B g C :=
  le_csSup (bounded_excess B g C hC) (excess_zero B g C)

lemma approximation_slack (hC : 0 ≤ C) : Approximation B g (slack B g C) C := by
  intro x hx
  have hc : IsClosed (B : Set M) := B.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  obtain ⟨w,hw,hm⟩ := closest _ hc ⟨0, zero_mem B⟩ x
  refine ⟨w,hw,sub_le_iff_le_add.mp (le_csSup (bounded_excess B g C hC) ?_)⟩
  exact ⟨x,hx,fun v hv => by rw [sub_add_cancel]; exact hm v hv⟩

omit [Nonempty n] in
lemma slack_le {r : ℝ} (gap : Approximation B g r C) : slack B g C ≤ r := by
  apply csSup_le ⟨0, excess_zero B g C⟩
  rintro z ⟨x,hx,hz⟩
  obtain ⟨w,hw,he⟩ := gap x hx
  exact le_of_add_le_add_right ((hz w hw).trans he)

end Finite

section Varying
variable {ι : Type v} {S : Type*} [Fintype S]
    {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (f : Filter ι)
    (B : ∀ i, StarSubalgebra ℂ (Matrix (n i) (n i) ℂ))
    (g : ∀ i, S → Matrix (n i) (n i) ℂ) (C : ℝ)

/-- The one direction of internality used here. Any bounded approximately
commuting family has a lift through the coordinate subalgebras. -/
def Lifts : Prop :=
  ∀ x : ∀ i, Matrix (n i) (n i) ℂ, (∀ i, Ball (x i)) →
    Tendsto (fun i => cost (matrixTrace (n i)) (g i) (x i)) f (𝓝 0) →
    ∃ w : ∀ i, Matrix (n i) (n i) ℂ, (∀ i, w i ∈ B i) ∧
      Tendsto (fun i => (matrixTrace (n i)).Q (x i - w i)) f (𝓝 0)

/-- Bounded-family form of the limiting spectral gap. The witness y
need only commute in the limit and need not belong to the finite algebras.
This input makes no reference to B. -/
def LimitGap : Prop :=
  ∀ x : ∀ i, Matrix (n i) (n i) ℂ, (∀ i, Ball (x i)) →
    ∃ y : ∀ i, Matrix (n i) (n i) ℂ, (∀ i, Ball (y i)) ∧
      Tendsto (fun i => cost (matrixTrace (n i)) (g i) (y i)) f (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f,
        (matrixTrace (n i)).Q (x i - y i) ≤ ε + C * cost (matrixTrace (n i)) (g i) (x i)

omit [∀ i, Nonempty (n i)] in
theorem uniformize (ε : ℝ)
    (h : ∀ x : ∀ i, Matrix (n i) (n i) ℂ, (∀ i, Ball (x i)) →
      ∀ᶠ i in f, ∃ w ∈ B i,
        (matrixTrace (n i)).Q (x i - w) ≤ ε + C * cost (matrixTrace (n i)) (g i) (x i)) :
    ∀ᶠ i in f, Approximation (B i) (g i) ε C := by
  classical
  have witness (i) : ∃ x : Matrix (n i) (n i) ℂ, Ball x ∧
      ((∃ w ∈ B i, (matrixTrace (n i)).Q (x-w) ≤
        ε + C * cost (matrixTrace (n i)) (g i) x) → Approximation (B i) (g i) ε C) := by
    by_cases ha : Approximation (B i) (g i) ε C
    · exact ⟨0, ball_zero, fun _ => ha⟩
    unfold Approximation at ha
    obtain ⟨x,hx⟩ := not_forall.mp ha
    obtain ⟨hb, hw⟩ := Classical.not_imp.mp hx
    exact ⟨x,hb,fun h' => (hw h').elim⟩
  choose x hb hx using witness
  exact (h x hb).mono (fun i hi => hx i hi)

theorem eventually_gap (lift : Lifts f B g) (gap : LimitGap f g C)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in f, Approximation (B i) (g i) ε C := by
  apply uniformize
  intro x hx
  obtain ⟨y,hy,hyc,hyx⟩ := gap x hx
  obtain ⟨w,hw,hwlim⟩ := lift y hy hyc
  have ht := (hwlim.sqrt.const_mul 4).add hwlim
  simp only [Real.sqrt_zero, mul_zero, zero_add] at ht
  filter_upwards [hyx (ε/2) (half_pos hε), ht.eventually (gt_mem_nhds (half_pos hε))]
    with i hi hi'
  exact ⟨w i, hw i, by linarith only [hi, hi', change_lift (x i) (y i) (w i) (hx i) (hy i)]⟩

/-- A single nonnegative error tending to zero, uniform in all choices of
contractions on a matrix space that can vary at every coordinate. -/
theorem slack_vanishes (hC : 0 ≤ C) (lift : Lifts f B g) (gap : LimitGap f g C) :
    Tendsto (fun i => slack (B i) (g i) C) f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gap f B g C lift gap (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (slack_nonneg _ _ _ hC)]
  exact (slack_le _ _ _ hi).trans_lt (half_lt_self hε)

/-- Appendix A, equation (5). The inputs are only internality on bounded
families and the limiting gap. This constructs the finite atom systems. -/
theorem uniform_center (hC : 0 ≤ C) (lift : Lifts f B g) (gap : LimitGap f g C) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ Tendsto d f (𝓝 0) ∧
      ∀ i, ∃ (α : Type u) (_ : Fintype α) (E : Resolution α (Matrix (n i) (n i) ℂ)),
        Atoms (B i) E ∧
        CenterBound E (matrixTrace (n i)) (g i) (units (B i)) (d i) C := by
  refine ⟨fun i => slack (B i) (g i) C, fun _ => slack_nonneg _ _ _ hC,
    slack_vanishes f B g C hC lift gap, fun i => ?_⟩
  obtain ⟨α, ia, E, he⟩ := exists_atoms (B i)
  exact ⟨α,ia,E,he,center_bound _ _ he _ _ _ (approximation_slack _ _ _ hC)⟩

end Varying
end Sec7.Geometry
