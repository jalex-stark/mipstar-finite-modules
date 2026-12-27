import LeanMipstar.ParRep.Prob

/-!
# BVY Section 4.4, averaging tools for `prop:local_unitaries`

The averages `𝔼_{R ∼ p} 𝔼_{XY ∼ μ} φ(R, X, Y)` used in the proof of `prop:local_unitaries`
(`scratch/refs/bvy/anchoring-arxiv.tex`, lines 1445–1565), as the weighted sum `L44.Lw μ p φ`,
with: linearity and monotonicity, Cauchy–Schwarz, the anchor step (a term at `x = ⊥` or `y = ⊥`
costs a factor `α⁻¹`, from `μ(⊥, y) = α μ_Y(y)`), and the change of measure between two laws of
`R` at the cost of their total variation distance.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

namespace L44

section Lw

variable {R X Y : Type*} [Fintype R] [Fintype X] [Fintype Y]

/-- `𝔼_{R ∼ p} 𝔼_{XY ∼ μ} φ = ∑_r p(r) ∑_{x,y} μ(x,y) φ(r,x,y)`. -/
noncomputable def Lw (μ : X → Y → ℝ) (p : R → ℝ) (φ : R → X → Y → ℝ) : ℝ :=
  ∑ r, p r * ∑ x, ∑ y, μ x y * φ r x y

/-- `Lw` is additive in `φ`. -/
theorem Lw_add (μ : X → Y → ℝ) (p : R → ℝ) (φ ψ : R → X → Y → ℝ) :
    Lw μ p (fun r x y => φ r x y + ψ r x y) = Lw μ p φ + Lw μ p ψ := by
  simp only [Lw, mul_add, Finset.sum_add_distrib]

/-- `Lw` commutes with scalars. -/
theorem Lw_mul (μ : X → Y → ℝ) (p : R → ℝ) (c : ℝ) (φ : R → X → Y → ℝ) :
    Lw μ p (fun r x y => c * φ r x y) = c * Lw μ p φ := by
  simp only [Lw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- `Lw` is monotone in `φ` for nonnegative weights. -/
theorem Lw_mono {μ : X → Y → ℝ} {p : R → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) (hp : ∀ r, 0 ≤ p r)
    {φ ψ : R → X → Y → ℝ} (h : ∀ r x y, φ r x y ≤ ψ r x y) : Lw μ p φ ≤ Lw μ p ψ :=
  Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h r x y) (hμ x y)) (hp r)

/-- `Lw ≥ 0` for nonnegative weights and integrand. -/
theorem Lw_nonneg {μ : X → Y → ℝ} {p : R → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) (hp : ∀ r, 0 ≤ p r)
    {φ : R → X → Y → ℝ} (h : ∀ r x y, 0 ≤ φ r x y) : 0 ≤ Lw μ p φ :=
  Finset.sum_nonneg fun r _ => mul_nonneg (hp r) (Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hμ x y) (h r x y))

/-- The order of summation of `lem:norms-are-close`: `∑_{x,y} μ(x,y) ∑_r p(r) φ(r,x,y)`. -/
theorem Lw_swap (μ : X → Y → ℝ) (p : R → ℝ) (φ : R → X → Y → ℝ) :
    Lw μ p φ = ∑ x, ∑ y, μ x y * ∑ r, p r * φ r x y := by
  simp only [Lw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => by ring

/-- `Lw` of a function of `(r, x)` only: `∑_r p(r) ∑_x μ_X(x) φ(r,x)`. -/
theorem Lw_fst (μ : X → Y → ℝ) (p : R → ℝ) (φ : R → X → ℝ) :
    Lw μ p (fun r x _ => φ r x) = ∑ r, p r * ∑ x, (∑ y, μ x y) * φ r x := by
  simp only [Lw, Finset.sum_mul]

/-- `Lw` of a function of `(r, y)` only: `∑_r p(r) ∑_y μ_Y(y) φ(r,y)`. -/
theorem Lw_snd (μ : X → Y → ℝ) (p : R → ℝ) (φ : R → Y → ℝ) :
    Lw μ p (fun r _ y => φ r y) = ∑ r, p r * ∑ y, (∑ x, μ x y) * φ r y := by
  simp only [Lw, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_comm]

/-- Cauchy–Schwarz: `𝔼 φ ≤ √(𝔼 φ²) √(𝔼 1)`. -/
theorem Lw_cs {μ : X → Y → ℝ} {p : R → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) (hp : ∀ r, 0 ≤ p r)
    (φ : R → X → Y → ℝ) :
    Lw μ p φ ≤ √(Lw μ p fun r x y => φ r x y ^ 2) * √(Lw μ p fun _ _ _ => 1) := by
  set w : R × X × Y → ℝ := fun q => p q.1 * μ q.2.1 q.2.2 with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => mul_nonneg (hp _) (hμ _ _)
  have key : ∀ g : R → X → Y → ℝ, Lw μ p g = ∑ q, w q * g q.1 q.2.1 q.2.2 := by
    intro g
    simp only [Lw, Fintype.sum_prod_type, hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun q => √(w q) * φ q.1 q.2.1 q.2.2) (fun q => √(w q))
  have e1 : ∀ q, √(w q) * φ q.1 q.2.1 q.2.2 * √(w q) = w q * φ q.1 q.2.1 q.2.2 := fun q => by
    rw [mul_right_comm, Real.mul_self_sqrt (hw0 q)]
  have e2 : ∀ q, (√(w q) * φ q.1 q.2.1 q.2.2) ^ 2 = w q * φ q.1 q.2.1 q.2.2 ^ 2 := fun q => by
    rw [mul_pow, Real.sq_sqrt (hw0 q)]
  have e3 : ∀ q, √(w q) ^ 2 = w q * 1 := fun q => by rw [Real.sq_sqrt (hw0 q), mul_one]
  simp only [e1, e2, e3] at h
  rw [key, key, key, ← Real.sqrt_mul (Finset.sum_nonneg fun q _ =>
    mul_nonneg (hw0 q) (sq_nonneg _))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- `𝔼 1 ≤ 1` for sub-probability weights. -/
theorem Lw_one_le {μ : X → Y → ℝ} {p : R → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) (hp : ∀ r, 0 ≤ p r)
    (hμ1 : ∑ x, ∑ y, μ x y ≤ 1) (hp1 : ∑ r, p r ≤ 1) : (Lw μ p fun _ _ _ => 1) ≤ 1 := by
  simp only [Lw, mul_one]
  calc ∑ r, p r * ∑ x, ∑ y, μ x y ≤ ∑ r, p r * 1 :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left hμ1 (hp r)
    _ ≤ 1 := by simpa using hp1

/-- Cauchy–Schwarz with sub-probability weights: `𝔼 |φ| ≤ √(𝔼 φ²)`. -/
theorem Lw_abs_le_sqrt {μ : X → Y → ℝ} {p : R → ℝ} (hμ : ∀ x y, 0 ≤ μ x y)
    (hp : ∀ r, 0 ≤ p r) (hμ1 : ∑ x, ∑ y, μ x y ≤ 1) (hp1 : ∑ r, p r ≤ 1)
    (φ : R → X → Y → ℝ) :
    (Lw μ p fun r x y => |φ r x y|) ≤ √(Lw μ p fun r x y => φ r x y ^ 2) := by
  refine (Lw_cs hμ hp _).trans ?_
  simp only [sq_abs]
  have h1 := Lw_one_le hμ hp hμ1 hp1
  calc √(Lw μ p fun r x y => φ r x y ^ 2) * √(Lw μ p fun _ _ _ => 1)
      ≤ √(Lw μ p fun r x y => φ r x y ^ 2) * 1 := by
        gcongr; exact Real.sqrt_le_one.mpr h1
    _ = _ := mul_one _

/-- The anchor step on `X`: if `μ(x₀, y) = α ∑_x μ(x,y)` then
`∑_{x,y} μ(x,y) g(x₀,y) ≤ α⁻¹ ∑_{x,y} μ(x,y) g(x,y)` for `g ≥ 0`. -/
theorem sum_anchor_left [DecidableEq X] {μ : X → Y → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) {α : ℝ}
    (hα : 0 < α) {x₀ : X} (hμx : ∀ y, μ x₀ y = α * ∑ x, μ x y) {g : X → Y → ℝ}
    (hg : ∀ x y, 0 ≤ g x y) :
    ∑ x, ∑ y, μ x y * g x₀ y ≤ α⁻¹ * ∑ x, ∑ y, μ x y * g x y := by
  have e : ∀ y, ∑ x, μ x y = α⁻¹ * μ x₀ y := fun y => by
    rw [hμx y, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e, mul_assoc, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα.le)
  exact Finset.single_le_sum (f := fun x => ∑ y, μ x y * g x y)
    (fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hμ x y) (hg x y)) (Finset.mem_univ x₀)

/-- The anchor step on `Y`: if `μ(x, y₀) = α ∑_y μ(x,y)` then
`∑_{x,y} μ(x,y) g(x,y₀) ≤ α⁻¹ ∑_{x,y} μ(x,y) g(x,y)` for `g ≥ 0`. -/
theorem sum_anchor_right [DecidableEq Y] {μ : X → Y → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) {α : ℝ}
    (hα : 0 < α) {y₀ : Y} (hμy : ∀ x, μ x y₀ = α * ∑ y, μ x y) {g : X → Y → ℝ}
    (hg : ∀ x y, 0 ≤ g x y) :
    ∑ x, ∑ y, μ x y * g x y₀ ≤ α⁻¹ * ∑ x, ∑ y, μ x y * g x y := by
  have e : ∀ x, ∑ y, μ x y = α⁻¹ * μ x y₀ := fun x => by
    rw [hμy x, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  simp only [← Finset.sum_mul, e, mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hα.le)
  exact Finset.single_le_sum (f := fun y => μ x y * g x y)
    (fun y _ => mul_nonneg (hμ x y) (hg x y)) (Finset.mem_univ y₀)

/-- `Lw` version of `sum_anchor_left`. -/
theorem Lw_anchor_left [DecidableEq X] {μ : X → Y → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) {p : R → ℝ}
    (hp : ∀ r, 0 ≤ p r) {α : ℝ} (hα : 0 < α) {x₀ : X} (hμx : ∀ y, μ x₀ y = α * ∑ x, μ x y)
    {φ : R → X → Y → ℝ} (hφ : ∀ r x y, 0 ≤ φ r x y) :
    (Lw μ p fun r _ y => φ r x₀ y) ≤ α⁻¹ * Lw μ p φ := by
  unfold Lw
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_anchor_left hμ hα hμx (hφ r)) (hp r)

/-- `Lw` version of `sum_anchor_right`. -/
theorem Lw_anchor_right [DecidableEq Y] {μ : X → Y → ℝ} (hμ : ∀ x y, 0 ≤ μ x y) {p : R → ℝ}
    (hp : ∀ r, 0 ≤ p r) {α : ℝ} (hα : 0 < α) {y₀ : Y} (hμy : ∀ x, μ x y₀ = α * ∑ y, μ x y)
    {φ : R → X → Y → ℝ} (hφ : ∀ r x y, 0 ≤ φ r x y) :
    (Lw μ p fun r x _ => φ r x y₀) ≤ α⁻¹ * Lw μ p φ := by
  unfold Lw
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_anchor_right hμ hα hμy (hφ r)) (hp r)

/-- Change of measure on `R` (`lem:tv-dist`-style): if `0 ≤ 𝔼_{XY} φ(r,·) ≤ 2` for every `r`,
then `𝔼_{R∼p} 𝔼_{XY} φ ≤ 𝔼_{R∼q} 𝔼_{XY} φ + 4 ‖p - q‖_TV`. -/
theorem Lw_change (μ : X → Y → ℝ) (p q : R → ℝ) (φ : R → X → Y → ℝ)
    (h0 : ∀ r, 0 ≤ ∑ x, ∑ y, μ x y * φ r x y) (h2 : ∀ r, ∑ x, ∑ y, μ x y * φ r x y ≤ 2) :
    Lw μ p φ ≤ Lw μ q φ + 4 * tvDist p q := by
  have key : Lw μ p φ - Lw μ q φ ≤ 4 * tvDist p q := by
    have e : Lw μ p φ - Lw μ q φ = ∑ r, (p r - q r) * ∑ x, ∑ y, μ x y * φ r x y := by
      simp only [Lw, ← Finset.sum_sub_distrib, sub_mul]
    rw [e, tvDist, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    calc (p r - q r) * ∑ x, ∑ y, μ x y * φ r x y
        ≤ |p r - q r| * ∑ x, ∑ y, μ x y * φ r x y :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (h0 r)
      _ ≤ |p r - q r| * 2 := mul_le_mul_of_nonneg_left (h2 r) (abs_nonneg _)
      _ = 4 * (1 / 2) * |p r - q r| := by ring
  linarith

end Lw

end L44

end BVY4

end MIPStar
