import LeanMipstar.ParRep.L43Core

/-!
# `lem:norms-are-close`: the per-coordinate bound (BVY, lines 1320–1444)

For a fixed coordinate `i`, with questions `Q = X × Y` under the anchored law `μ`, we derive the
two conclusions of `lem:norms-are-close` from the core inequality `l43_core`, once the
"badness" `B = A₁/μ(⊥,⊥) + 3A₁ + 2T₄` is at most `s ≤ 1/2`:

* `∑_{x,y} μ ∑_r cR_⊥ r (1 - γ_{x,y}/γ_⊥)² ≤ 2 s` (line 1404–1416), and
* `∑_{x,y} μ ∑_r cR_⊥ r (1 - γ_{⊥/x,y}/γ_⊥)² ≤ 3 s` (lines 1420–1444, using
  `γ_{⊥/x,y}² = η γ_{⊥,y}² + (1 - η) γ_{x,y}²` and `η/α = 1/2`).
-/

set_option linter.unusedSectionVars false

namespace MIPStar

namespace BVY4

namespace L43

open Finset

variable {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R]

/-- `|1 - (η a + (1 - η) b)| ≤ η |1 - a| + (1 - η) |1 - b|` for `η ∈ [0,1]`. -/
theorem l43_abs_mix_le {η a b : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    |1 - (η * a + (1 - η) * b)| ≤ η * |1 - a| + (1 - η) * |1 - b| := by
  have : 1 - (η * a + (1 - η) * b) = η * (1 - a) + (1 - η) * (1 - b) := by ring
  rw [this]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - η)]

/-- BVY `lem:norms-are-close`, per coordinate (lines 1395–1444). Here `μ` is the anchored law
(`μ(x₀,y) = α ∑_x μ(x,y)`, `μ(x₀,y₀) = α²`), `H q r = c r γ_q(r)²` (line 1404), `γ'` is
`γ_{⊥/x,y}` with `γ'² = η γ_{⊥,y}² + (1-η) γ_{x,y}²` (`gamma_def_3` and mixing), `η = α/2`,
and `cR = cR_{(x₀,y₀)}` is the conditional law of `R` given `⊥⊥`. If
`A₁/α² + 3A₁ + 2T₄ ≤ s ≤ 1/2`, both averaged squared ratio deviations are small. -/
theorem l43_bound (μ : X → Y → ℝ) (H : X × Y → R → ℝ)
    (c : R → ℝ) (g g' : X → Y → R → ℝ) (x₀ : X) (y₀ : Y) {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hμ0 : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1) (hμ00 : μ x₀ y₀ = α ^ 2)
    (hanc : ∀ y, μ x₀ y = α * ∑ x, μ x y)
    (hc : ∀ r, 0 ≤ c r) (hg : ∀ x y r, 0 ≤ g x y r) (hg' : ∀ x y r, 0 ≤ g' x y r)
    (hH : ∀ q r, H q r = c r * g q.1 q.2 r ^ 2)
    (hmix : ∀ x y r, g' x y r ^ 2 = α / 2 * g x₀ y r ^ 2 + (1 - α / 2) * g x y r ^ 2)
    (hB : (∑ q : X × Y, |μ q.1 q.2 * ∑ r', H q r' - μ q.1 q.2|) / α ^ 2 +
        3 * ∑ q : X × Y, |μ q.1 q.2 * ∑ r', H q r' - μ q.1 q.2| +
        2 * ∑ q : X × Y, μ q.1 q.2 *
          tvDist (l43cR (fun q => μ q.1 q.2) H (x₀, y₀)) (l43cR (fun q => μ q.1 q.2) H q) ≤ s)
    (hs : s ≤ 1 / 2) :
    (∑ x, ∑ y, μ x y * ∑ r, l43cR (fun q => μ q.1 q.2) H (x₀, y₀) r *
        (1 - g x y r / g x₀ y₀ r) ^ 2 ≤ 2 * s) ∧
    (∑ x, ∑ y, μ x y * ∑ r, l43cR (fun q => μ q.1 q.2) H (x₀, y₀) r *
        (1 - g' x y r / g x₀ y₀ r) ^ 2 ≤ 3 * s) := by
  set μ' : X × Y → ℝ := fun q => μ q.1 q.2 with hμ'
  set L := l43cR μ' H (x₀, y₀) with hL
  have hH0 : ∀ q r, 0 ≤ H q r := fun q r => by rw [hH]; exact mul_nonneg (hc r) (sq_nonneg _)
  have hμ'0 : ∀ q, 0 ≤ μ' q := fun q => hμ0 _ _
  have hL0 : ∀ r, 0 ≤ L r := l43_cR_nonneg μ' H hμ'0 hH0 _
  have hμ'1 : ∑ q, μ' q = 1 := by rw [Fintype.sum_prod_type]; exact hμ1
  have hq₀ : 0 < μ' (x₀, y₀) := by simp only [hμ', hμ00]; positivity
  set A₁ := ∑ q : X × Y, |μ q.1 q.2 * ∑ r', H q r' - μ q.1 q.2| with hA₁
  set T₄ := ∑ q : X × Y, μ q.1 q.2 * tvDist (l43cR μ' H (x₀, y₀)) (l43cR μ' H q) with hT₄
  have hA0 : 0 ≤ A₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT0 : 0 ≤ T₄ := Finset.sum_nonneg fun q _ => mul_nonneg (hμ'0 q) (tvDist_nonneg _ _)
  have hα2 : 0 < α ^ 2 := by positivity
  -- `F x y = ∑_r L r |1 - γ_{x,y}²/γ_⊥²|` and `E = ∑ μ F`
  set F : X → Y → ℝ := fun x y => ∑ r, L r * |1 - g x y r ^ 2 / g x₀ y₀ r ^ 2| with hF
  have hF0 : ∀ x y, 0 ≤ F x y := fun x y =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hL0 r) (abs_nonneg _)
  set E := ∑ x, ∑ y, μ x y * F x y with hEdef
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hμ0 x y) (hF0 x y)
  -- the core inequality
  have hcore := l43_core μ' H (fun q r => g q.1 q.2 r) c (x₀, y₀) hμ'0 hμ'1 hq₀ hc hH
  have hEq : ∑ q, μ' q * ∑ r, l43cR μ' H (x₀, y₀) r *
      |1 - g q.1 q.2 r ^ 2 / g x₀ y₀ r ^ 2| = E := by
    rw [Fintype.sum_prod_type]
  rw [hEq] at hcore
  simp only [hμ', hμ00] at hcore
  -- `S_⊥ ≥ 1/2`
  set S₀ := ∑ r', H (x₀, y₀) r' with hS₀
  have hdev : α ^ 2 * |S₀ - 1| ≤ A₁ := by
    rw [← abs_of_pos hα2, ← abs_mul]
    have := Finset.single_le_sum (f := fun q : X × Y => |μ q.1 q.2 * ∑ r', H q r' - μ q.1 q.2|)
      (fun q _ => abs_nonneg _) (Finset.mem_univ (x₀, y₀))
    simp only [hμ00] at this
    calc |α ^ 2 * (S₀ - 1)| = |α ^ 2 * S₀ - α ^ 2| := by ring_nf
      _ ≤ A₁ := this
  have hAs : A₁ / α ^ 2 ≤ s := by
    have : 0 ≤ 3 * A₁ + 2 * T₄ := by positivity
    linarith
  have hS₀ : 1 / 2 ≤ S₀ := by
    have h1 : |S₀ - 1| ≤ s := by
      rw [div_le_iff₀ hα2] at hAs
      have : α ^ 2 * |S₀ - 1| ≤ s * α ^ 2 := hdev.trans hAs
      nlinarith [abs_nonneg (S₀ - 1)]
    have := (abs_le.1 h1).1
    linarith
  have hE : E ≤ 2 * s := by
    have h1 : S₀ * E ≤ s := hcore.trans hB
    nlinarith
  -- first conclusion
  have hfirst : ∑ x, ∑ y, μ x y * ∑ r, L r * (1 - g x y r / g x₀ y₀ r) ^ 2 ≤ E := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (hμ0 x y)
    exact mul_le_mul_of_nonneg_left (l43_ratio_sq_le (hg x y r) (hg x₀ y₀ r)) (hL0 r)
  refine ⟨hfirst.trans hE, ?_⟩
  -- second conclusion
  have hη0 : 0 ≤ α / 2 := by positivity
  have hη1 : α / 2 ≤ 1 := by linarith
  have hpt : ∀ x y r, (1 - g' x y r / g x₀ y₀ r) ^ 2 ≤
      α / 2 * |1 - g x₀ y r ^ 2 / g x₀ y₀ r ^ 2| +
        (1 - α / 2) * |1 - g x y r ^ 2 / g x₀ y₀ r ^ 2| := by
    intro x y r
    refine (l43_ratio_sq_le (hg' x y r) (hg x₀ y₀ r)).trans ?_
    have : g' x y r ^ 2 / g x₀ y₀ r ^ 2 = α / 2 * (g x₀ y r ^ 2 / g x₀ y₀ r ^ 2) +
        (1 - α / 2) * (g x y r ^ 2 / g x₀ y₀ r ^ 2) := by
      rw [hmix]; ring
    rw [this]
    exact l43_abs_mix_le hη0 hη1
  have hsec : ∑ x, ∑ y, μ x y * ∑ r, L r * (1 - g' x y r / g x₀ y₀ r) ^ 2 ≤
      ∑ x, ∑ y, μ x y * (α / 2 * F x₀ y + (1 - α / 2) * F x y) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hμ0 x y)
    simp only [hF, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt x y r) (hL0 r)
    linarith
  have hsplit : ∑ x, ∑ y, μ x y * (α / 2 * F x₀ y + (1 - α / 2) * F x y) =
      α / 2 * ∑ y, (∑ x, μ x y) * F x₀ y + (1 - α / 2) * E := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      ring
    · rw [hEdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
  have hanc' : α / 2 * ∑ y, (∑ x, μ x y) * F x₀ y = 1 / 2 * ∑ y, μ x₀ y * F x₀ y := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hanc]
    field_simp
  have hrow : ∑ y, μ x₀ y * F x₀ y ≤ E := by
    have := Finset.single_le_sum (f := fun x => ∑ y, μ x y * F x y)
      (fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hμ0 x y) (hF0 x y))
      (Finset.mem_univ x₀)
    exact this
  have : ∑ x, ∑ y, μ x y * ∑ r, L r * (1 - g' x y r / g x₀ y₀ r) ^ 2 ≤ 3 / 2 * E := by
    rw [hsplit, hanc'] at hsec
    nlinarith
  linarith

end L43

end BVY4

end MIPStar
