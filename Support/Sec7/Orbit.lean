import Support.Sec7.Geometry

/-!
There is no group integration in this argument. Among all matrices
whose conjugates are within the specified radius of x, minimize the
squared norm. Strict midpoint convexity gives invariance.
-/
noncomputable section
open scoped Matrix.Norms.Frobenius
namespace Sec7.Geometry

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
local notation "Q" => Tr.Q (matrixTrace n)
variable (B : StarSubalgebra ℂ (Matrix n n ℂ))

def units (B : StarSubalgebra ℂ (Matrix n n ℂ)) (v : M) : Prop := v ∈ B ∧ Un v

def Fixed (x : M) := ∀ v, units B v → v * x = x * v

lemma un_star {v : M} (hv : Un v) : Un (star v) :=
  ⟨by simpa using hv.right, by simpa using hv.left⟩

lemma Q_ad {v : M} (hv : Un v) (x : M) : Q (v * x * star v) = Q x := by
  rw [(matrixTrace n).un_right (un_star hv), (matrixTrace n).un_left hv]

lemma unfix {x v : M} (hv : Un v) (h : x = v * x * star v) : v * x = x * v := by
  have g := congrArg (fun z => z * v) h
  simpa only [mul_assoc (v * x), hv.left, mul_one] using g.symm

lemma units_one : units B 1 := ⟨one_mem _, by constructor <;> simp⟩

theorem invariant_point [Nonempty n] (x : M) (R : ℝ)
    (h : ∀ v, units B v → Q (bracket v x) ≤ R) :
    ∃ y, Fixed B y ∧ Q (x-y) ≤ R := by
  let K : Set M := {y | ∀ v, units B v → Q (v*y - x*v) ≤ R}
  have hx : x ∈ K := h
  have hc : IsClosed K := by
    unfold K
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    exact continuous_Q.comp ((continuous_const.mul continuous_id).sub continuous_const)
  obtain ⟨y, hy, hmin⟩ := closest K hc ⟨x,hx⟩ 0
  simp only [zero_sub, Tr.Q_neg] at hmin
  refine ⟨y, ?_, ?_⟩
  · intro u hu
    have huK : u*y*star u ∈ K := by
      intro v hv
      have huv : units B (v*u) := ⟨mul_mem hv.1 hu.1, hv.2.mul hu.2⟩
      have he : v*(u*y*star u) - x*v = (v*u*y - x*(v*u))*star u := by
        rw [sub_mul, mul_assoc x (v*u), mul_assoc v u (star u), hu.2.right, mul_one]
        simp only [mul_assoc]
      rw [he, (matrixTrace n).un_right (un_star hu.2)]
      exact hy (v*u) huv
    apply unfix hu.2
    apply mid_unique _ _ _ (Q_ad hu.2 y).symm
    apply hmin
    intro v hv
    have he : v * mid y (u*y*star u) - x*v =
        mid (v*y-x*v) (v*(u*y*star u)-x*v) := by
      rw [← mid_sub]
      simp only [mid, mul_smul_comm, mul_add]
    rw [he]
    exact mid_le _ _ (hy v hv) (huK v hv)
  · rw [(matrixTrace n).Q_sub_swap]
    simpa only [one_mul, mul_one] using hy 1 (units_one B)

/-- Uniqueness of the best approximation forces equivariance. -/
theorem nearest_fixed [Nonempty n] (y : M) (hy : Fixed B y) :
    ∃ z ∈ B, Fixed B z ∧ ∀ w ∈ B, Q (y-z) ≤ Q (y-w) := by
  have hc : IsClosed (B : Set M) := B.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  obtain ⟨z, hz, hm⟩ := closest (B : Set M) hc ⟨0, zero_mem B⟩ y
  change z ∈ B at hz
  refine ⟨z,hz,?_,hm⟩
  intro v hv
  have hvz : v*z*star v ∈ B := mul_mem (mul_mem hv.1 hz) (star_mem hv.1)
  have hvy : v*y*star v = y := by rw [hy v hv, mul_assoc, hv.2.right, mul_one]
  have hq : Q (z-y) = Q (v*z*star v-y) := by
    have he : v*z*star v-y = v*(z-y)*star v := by rw [mul_sub, sub_mul, hvy]
    rw [he, Q_ad hv.2]
  have hd : mid z (v*z*star v) ∈ B := by
    simpa only [mid, Complex.coe_smul] using B.smul_mem (add_mem hz hvz) (((1/2:ℝ)):ℂ)
  have hmid : Q (z-y) ≤ Q (mid (z-y) (v*z*star v-y)) := by
    rw [← mid_sub, (matrixTrace n).Q_sub_swap z, (matrixTrace n).Q_sub_swap (mid _ _)]
    exact hm _ hd
  exact unfix hv.2 (sub_left_inj.mp (mid_unique _ _ hmid hq))


lemma orthogonal {y z : M} (hz : z ∈ B) (hm : ∀ w ∈ B, Q (y-z) ≤ Q (y-w))
    (a : M) (ha : a ∈ B) : dot (y-z) a = 0 := by
  let r := dot (y-z) a / (Q a + 1)
  have hn := (matrixTrace n).nn a
  have hr : r * (Q a + 1) = dot (y-z) a :=
    div_mul_cancel₀ _ (by linarith)
  have hsm : r • a ∈ B := by simpa only [Complex.coe_smul] using B.smul_mem ha (r:ℂ)
  have h := hm _ (add_mem hz hsm)
  rw [← sub_sub, sub_sq (y-z), Q_smul, dot_smul, ← hr] at h
  have he : r = 0 := by nlinarith [mul_nonneg (sq_nonneg r) hn]
  rw [← hr, he, zero_mul]

/-- This comparison preserves coefficient one on both squared errors.
The initial approximant w can be arbitrary. -/
lemma compare {y z : M} (hz : z ∈ B) (hm : ∀ w ∈ B, Q (y-z) ≤ Q (y-w))
    (x w : M) (hw : w ∈ B) : Q (x-z) ≤ Q (x-w) + Q (x-y) := by
  have ho := orthogonal B hz hm (w-z) (sub_mem hw hz)
  have he : dot (x-z) (w-z) = dot (x-y) (w-z) + dot (y-z) (w-z) := by
    rw [← show (x-y)+(y-z) = x-z by abel]
    simp only [dot, star_add, add_mul, map_add]
  have h1 := sub_sq (x-z) (w-z)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := (matrixTrace n).nn ((x-y)-(w-z))
  rw [sub_sq] at h2
  linarith only [h1, h2, ho, he]

theorem central_approximation [Nonempty n] (x w : M) (hw : w ∈ B) (R : ℝ)
    (h : ∀ v, units B v → Q (bracket v x) ≤ R) :
    ∃ z ∈ B, Fixed B z ∧ Q (x-z) ≤ Q (x-w) + R := by
  obtain ⟨y,hy,hyx⟩ := invariant_point B x R h
  obtain ⟨z,hz,hfix,hm⟩ := nearest_fixed B y hy
  exact ⟨z,hz,hfix,(compare B hz hm x w hw).trans (add_le_add le_rfl hyx)⟩

end Sec7.Geometry
