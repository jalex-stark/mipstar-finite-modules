import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothing with a uniform additive error

The orbit may live in a different metric space at every coordinate.
The approximate gap is needed only along the orbit. For a lazy conjugation
average, this permits using a certificate valid on operator norm contractions.
The Hilbert space below uses the real part of the normalized trace pairing.
-/

open Filter Topology Finset
open scoped InnerProductSpace

namespace Sec7.Smooth

/-- One step loses at least the squared distance moved.
The approximate gap bounds that squared distance from below. -/
structure Orbit {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (E : ℕ → ℝ)
    (κ δ : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ E i
  drop : ∀ i, E (i + 1) + dist (x (i + 1)) (x i) ^ 2 ≤ E i
  gap : ∀ i, κ * E i - δ ≤ dist (x (i + 1)) (x i) ^ 2

/-- The two quadratic form inequalities for a self-adjoint Laplacian
between zero and the identity suffice for the energy decrease. -/
theorem laplacian_orbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : H →ₗ[ℝ] H) (x : ℕ → H) {κ δ : ℝ}
    (hsym : ∀ v w, ⟪v, D w⟫_ℝ = ⟪D v, w⟫_ℝ)
    (hform : ∀ v, 0 ≤ ⟪v, D v⟫_ℝ ∧ ⟪v, D v⟫_ℝ ≤ ‖v‖ ^ 2)
    (hx : ∀ i, x (i + 1) = x i - D (x i))
    (hgap : ∀ i, κ * ⟪x i, D (x i)⟫_ℝ - δ ≤ ‖D (x i)‖ ^ 2) :
    Orbit x (fun i => ⟪x i, D (x i)⟫_ℝ) κ δ := by
  have hs (i : ℕ) : dist (x (i + 1)) (x i) = ‖D (x i)‖ := by
    rw [dist_comm, dist_eq_norm, hx i, sub_sub_cancel]
  refine ⟨fun i => (hform (x i)).1, ?_, ?_⟩
  · intro i
    rw [hs i, hx i, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hsym (x i) (D (x i)), real_inner_self_eq_norm_sq]
    linarith only [(hform (D (x i))).2]
  · intro i
    rw [hs i]
    exact hgap i

section Finite

variable {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {E : ℕ → ℝ} {κ δ : ℝ}

/-- Exponential decay to a floor depending only on the gap and additive error. -/
theorem Orbit.energy (h : Orbit x E κ δ) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hd : 0 ≤ δ) (t : ℕ) :
    E t ≤ (1 - κ) ^ t * E 0 + δ / κ := by
  induction t with
  | zero =>
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg hd hk.le)
  | succ t ih =>
    have aux := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hk')
    rw [pow_succ]
    linarith only [h.drop t, h.gap t, aux, mul_div_cancel₀ δ hk.ne']

/-- Bound the step length by the square root of the decaying energy,
separating out the fixed square root of the floor. -/
theorem Orbit.step (h : Orbit x E κ δ) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hd : 0 ≤ δ) (t : ℕ) :
    dist (x (t + 1)) (x t) ≤
      Real.sqrt (1 - κ) ^ t * Real.sqrt (E 0) + Real.sqrt (δ / κ) := by
  have hq : (Real.sqrt (1 - κ) ^ t) ^ 2 = (1 - κ) ^ t := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (sub_nonneg.mpr hk')]
  calc
    _ ≤ Real.sqrt (E t) :=
      Real.le_sqrt_of_sq_le (by linarith only [h.nonneg (t+1), h.drop t])
    _ ≤ _ := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [add_sq, mul_pow, hq, Real.sq_sqrt (h.nonneg 0), Real.sq_sqrt (div_nonneg hd hk.le)]
      exact (h.energy hk hk' hd t).trans
        (add_le_add_left (le_add_of_nonneg_right (by positivity)) _)

/-- Only the floor grows with the chosen iteration count. The coefficient
of the initial displacement is independent of that count and of the space. -/
theorem Orbit.displacement (h : Orbit x E κ δ) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hd : 0 ≤ δ) (t : ℕ) :
    dist (x t) (x 0) ≤
      Real.sqrt (E 0) / (1 - Real.sqrt (1 - κ)) + (t : ℝ) * Real.sqrt (δ / κ) := by
  let q := Real.sqrt (1 - κ)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have partial_sum (n : ℕ) : dist (x n) (x 0) ≤
      (∑ i ∈ range n, q ^ i) * Real.sqrt (E 0) + (n : ℝ) * Real.sqrt (δ / κ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (dist_triangle (x (n+1)) (x n) (x 0)).trans ?_
      have hs := h.step hk hk' hd n
      rw [sum_range_succ, Nat.cast_succ]
      dsimp only [q] at *
      linarith only [ih, hs]
  refine (partial_sum t).trans (add_le_add_left ?_ _)
  apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
  rw [mul_right_comm, geom_sum_mul_neg]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (sub_le_self _ (pow_nonneg hq t))

end Finite

section Limits

variable {ι : Type*} {f : Filter ι} {n : ι → ℕ} {a b : ι → ℝ}

/-- Rapid decay along a filter, measured against a separate integer scale.
Neither a monotone scale nor a numerical rate for the initial error is required. -/
def Rapid (f : Filter ι) (n : ι → ℕ) (a : ι → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun i => (n i : ℝ) ^ k * a i) f (𝓝 0)

theorem Rapid.of_le (hb : Rapid f n b) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) : Rapid f n a := by
  intro k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hb k)
    (fun i => mul_nonneg (by positivity) (ha i))
    (fun i => mul_le_mul_of_nonneg_left (hab i) (by positivity))

theorem Rapid.add (ha : Rapid f n a) (hb : Rapid f n b) :
    Rapid f n (fun i => a i + b i) := by
  intro k
  simpa only [mul_add, zero_add] using (ha k).add (hb k)

theorem Rapid.div_const (ha : Rapid f n a) (c : ℝ) :
    Rapid f n (fun i => a i / c) := by
  intro k
  simpa only [mul_div_assoc, zero_div] using (ha k).div_const c

theorem Rapid.sqrt (ha : Rapid f n a) : Rapid f n (fun i => Real.sqrt (a i)) := by
  intro k
  have ht := (ha (k * 2)).sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  change Real.sqrt ((n i : ℝ) ^ (k * 2) * a i) = _
  rw [pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem rapid_geometric (hn : Tendsto n f atTop) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Rapid f n (fun i => r ^ n i) := by
  intro k
  exact (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr').comp hn

variable {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    {x : ∀ i, ℕ → X i} {E : ι → ℕ → ℝ} {κ : ℝ} {δ : ι → ℝ}

/-- All bounded initial energies lead to rapidly small final energies.
Here the normalization is E(0) ≤ 1, as for a contraction in normalized trace. -/
theorem rapid_energy (h : ∀ i, Orbit (x i) (E i) κ (δ i))
    (hk : 0 < κ) (hk' : κ ≤ 1) (hd : ∀ i, 0 ≤ δ i)
    (hn : Tendsto n f atTop) (hδ : Rapid f n δ) (he : ∀ i, E i 0 ≤ 1) :
    Rapid f n (fun i => E i (n i)) := by
  have hg := rapid_geometric hn (sub_nonneg.mpr hk') (sub_lt_self (1 : ℝ) hk)
  apply (hg.add (hδ.div_const κ)).of_le (fun i => (h i).nonneg _)
  intro i
  refine ((h i).energy hk hk' (hd i) (n i)).trans ?_
  exact add_le_add_left (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hk') _) (he i)) _

/-- A generator displacement whose square is controlled by the final energy
is rapidly small, even if the generator is selected anew at every coordinate. -/
theorem rapid_displacement_of_energy {d e : ι → ℝ} {C : ℝ}
    (he : Rapid f n e) (hd : ∀ i, 0 ≤ d i) (hbound : ∀ i, d i ^ 2 ≤ C * e i) :
    Rapid f n d := by
  have hmul : Rapid f n (fun i => C * e i) := by
    intro k
    simpa only [mul_left_comm C, mul_zero] using (he k).const_mul C
  exact hmul.sqrt.of_le hd (fun i => Real.le_sqrt_of_sq_le (hbound i))

/-- Qualitatively small initial energy suffices for the actual smoothed
points to remain close to their starting points. Only the rapid error
is multiplied by the iteration count. -/
theorem small_displacement (h : ∀ i, Orbit (x i) (E i) κ (δ i))
    (hk : 0 < κ) (hk' : κ ≤ 1) (hd : ∀ i, 0 ≤ δ i)
    (hδ : Rapid f n δ) (he : Tendsto (fun i => E i 0) f (𝓝 0)) :
    Tendsto (fun i => dist (x i (n i)) (x i 0)) f (𝓝 0) := by
  have init := he.sqrt.div_const (1 - Real.sqrt (1 - κ))
  have floor_term := (hδ.div_const κ).sqrt 1
  have hup := init.add floor_term
  simp only [Real.sqrt_zero, zero_div, zero_add, pow_one] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => dist_nonneg) (fun i => (h i).displacement hk hk' (hd i) (n i))

end Limits

end Sec7.Smooth
