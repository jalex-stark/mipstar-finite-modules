import Mathlib

/-!
# Total variation distance on finite types

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), Section 2: the total variation distance
(line 434), `lem:trivial` (line 440) and `lem:data-processing` (line 464).

Distributions on a finite type are functions to `ℝ`; conditional distributions `R_{G|F}` are
functions `F → G → ℝ`. Nonnegativity and normalisation are explicit hypotheses where used.
-/

namespace MIPStar

variable {F G : Type*} [Fintype F] [Fintype G]

/-- The total variation distance `‖P - Q‖ = ½ ∑ₓ |P x - Q x|` (BVY, line 434). -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  (1 / 2) * ∑ x, |P x - Q x|

theorem tvDist_nonneg {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : 0 ≤ tvDist P Q := by
  unfold tvDist; positivity

theorem tvDist_comm {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : tvDist P Q = tvDist Q P := by
  simp only [tvDist, abs_sub_comm]

/-- The joint distribution `P_F R_{G|F}` on `F × G`. -/
def jointOf (P : F → ℝ) (R : F → G → ℝ) : F × G → ℝ := fun fg => P fg.1 * R fg.1 fg.2

/-- BVY, `lem:trivial` (line 440), first part:
`‖Q_F R_{G|F} - S_F R_{G|F}‖ = ‖Q_F - S_F‖`. -/
theorem tvDist_jointOf_left (Q S : F → ℝ) (R : F → G → ℝ) (hR0 : ∀ f g, 0 ≤ R f g)
    (hR1 : ∀ f, ∑ g, R f g = 1) : tvDist (jointOf Q R) (jointOf S R) = tvDist Q S := by
  simp only [tvDist, jointOf, Fintype.sum_prod_type, ← sub_mul, abs_mul, abs_of_nonneg (hR0 _ _),
    ← Finset.mul_sum, hR1, mul_one]

/-- BVY, `lem:trivial` (line 440), second part:
`‖R_F Q_{G|F} - R_F S_{G|F}‖ = 𝔼_{f ∼ R_F} ‖Q_{G|F=f} - S_{G|F=f}‖`. -/
theorem tvDist_jointOf_right (R : F → ℝ) (Q S : F → G → ℝ) (hR0 : ∀ f, 0 ≤ R f) :
    tvDist (jointOf R Q) (jointOf R S) = ∑ f, R f * tvDist (Q f) (S f) := by
  simp only [tvDist, jointOf, Fintype.sum_prod_type, ← mul_sub, abs_mul, abs_of_nonneg (hR0 _),
    ← Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  ring

/-- The marginal on `F` of a distribution on `F × G`. -/
def marginalFst (P : F × G → ℝ) : F → ℝ := fun f => ∑ g, P (f, g)

/-- BVY, `lem:data-processing` (line 464): `‖Q_F - S_F‖ ≤ ‖Q_{FG} - S_{FG}‖`. -/
theorem tvDist_marginalFst_le (Q S : F × G → ℝ) :
    tvDist (marginalFst Q) (marginalFst S) ≤ tvDist Q S := by
  simp only [tvDist, marginalFst, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  gcongr with f
  exact Finset.abs_sum_le_sum_abs _ _

/-- Data processing for an arbitrary function: `‖Q ∘ φ⁻¹ - S ∘ φ⁻¹‖ ≤ ‖Q - S‖`. -/
theorem tvDist_map_le {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω'] (φ : Ω → Ω')
    (Q S : Ω → ℝ) :
    tvDist (fun y => ∑ x with φ x = y, Q x) (fun y => ∑ x with φ x = y, S x) ≤ tvDist Q S := by
  simp only [tvDist, ← Finset.sum_sub_distrib]
  gcongr
  calc ∑ y, |∑ x with φ x = y, (Q x - S x)|
      ≤ ∑ y, ∑ x with φ x = y, |Q x - S x| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |Q x - S x| := Finset.sum_fiberwise _ _ _

end MIPStar
