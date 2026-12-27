import Support.Sec7.Scales
import Support.Sec7.Normalize
import Support.Sec7.Decompose

/-!
# Vanishing errors for weighted permutations and their completed pieces

Choose the mesh from the normalization errors, the radius from the sum of
the resulting relator bounds, and the exclusion threshold from the weighted
cost of the edits. No comparison of the rates of convergence is needed.
-/

noncomputable section
open Filter Topology Finset
namespace Sec7.PartitionRates
open Geometry BinTransport Decompose

variable {ι S Λ J : Type*} {f : Filter ι} {k : ι → ℕ} {d ε θ : ι → ℝ}
  {testError : ι → Λ → ℝ}

/-- The common squared error in the two directions of normalization. -/
theorem transport_zero (I : Type*) [Fintype I] (l₀ : ℕ) (C : ℝ)
    (hd : Tendsto d f (𝓝 0)) (hε : Tendsto ε f (𝓝 0)) (hθ : Tendsto θ f (𝓝 0)) :
    Tendsto (fun i => 10 * (d i + C * normalCost I l₀ (ε i) (θ i))) f (𝓝 0) := by
  have hn : Tendsto (fun i => normalCost I l₀ (ε i) (θ i)) f (𝓝 0) := by
    simpa only [normalCost, mul_zero, zero_add] using
      ((hε.const_mul 8).add (hθ.const_mul (2 * (l₀ : ℝ)^2))).const_mul (Fintype.card I : ℝ)
  simpa only [mul_zero, zero_add] using (hd.add (hn.const_mul C)).const_mul 10

/-- Sum the mean moved-mass estimates for the fixed list of relators. -/
theorem relator_zero [Fintype Λ] (rel : Λ → List (S ⊕ S)) {w r : ι → ℝ}
    (hw : Tendsto (fun i => Real.exp (w i)) f (𝓝 1)) (hr : Tendsto r f (𝓝 0))
    (htest : ∀ v, Tendsto (fun i => testError i v) f (𝓝 0)) :
    Tendsto (fun i => ∑ v, Real.exp (w i) *
      (((rel v).length : ℝ)^2 * (4 * r i) + 4 * testError i v)) f (𝓝 0) := by
  have h (v : Λ) : Tendsto (fun i => Real.exp (w i) *
      (((rel v).length : ℝ)^2 * (4 * r i) + 4 * testError i v)) f (𝓝 0) := by
    simpa only [mul_zero, zero_add] using hw.mul
      (((hr.const_mul 4).const_mul (((rel v).length : ℝ)^2)).add ((htest v).const_mul 4))
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun v _ => h v)

variable [Fintype S] [Fintype J]

/-- All the dependence of the growth coefficient on the radius is explicit. -/
theorem coeff_mul (R : Set (FreeGroup S)) (κ : ℝ) (z : J → MonoidAlgebra ℝ (PresentedGroup R))
    (K : ℕ) (a : ℝ) :
    coeff R κ z K * a = coeff R κ z 0 *
      (((Fintype.card (S ⊕ S) : ℝ) + 1)^K * a) := by
  simp only [coeff, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_zero]
  ring

/-- Use the actual coefficients in the finite decomposition. -/
theorem edit_zero (R : Set (FreeGroup S)) {κ : ℝ} (z : J → MonoidAlgebra ℝ (PresentedGroup R))
    (hκ : 0 < κ) (hκ' : κ ≤ 1) {e : ι → ℝ}
    (hk : Tendsto k f atTop) (he : Tendsto e f (𝓝 0)) :
    ∃ K : ι → ℕ, (∀ i, K i ≤ k i) ∧ Tendsto K f atTop ∧
      Tendsto (fun i => coeff R κ z (K i) * e i + tailCost S κ (K i)) f (𝓝 0) := by
  have hr : Real.sqrt (1 - κ) < 1 := by
    rw [Real.sqrt_lt (sub_nonneg.mpr hκ') zero_le_one, one_pow]
    exact sub_lt_self _ hκ
  obtain ⟨K, hle, hK, hsum, hpow⟩ :=
    Scales.slow_radius (Fintype.card (S ⊕ S)) (Real.sqrt_nonneg _) hr hk he
  refine ⟨K, hle, hK, ?_⟩
  simp_rw [show ∀ i, coeff R κ z (K i) * e i = _ from fun i => coeff_mul R κ z (K i) (e i)]
  simpa only [tailCost, mul_zero, zero_add] using
    (hsum.const_mul (coeff R κ z 0)).add
      ((hpow.const_mul (16 * degree S)).const_mul (4 / 3))

/-- Simultaneous limits for the finite bounds. The output controls the
implementation error uniformly over all signs and the total mass of excluded
pieces, even when individual bin weights are arbitrarily small. -/
theorem vanishing [Fintype Λ] (I : Type*) [Fintype I] (l₀ : ℕ) (C : ℝ)
    (rel : Λ → List (S ⊕ S)) (R : Set (FreeGroup S)) {κ : ℝ}
    (z : J → MonoidAlgebra ℝ (PresentedGroup R)) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hk : Tendsto k f atTop) (hd : Tendsto d f (𝓝 0))
    (hε : Tendsto ε f (𝓝 0)) (hθ : Tendsto θ f (𝓝 0))
    (htest : ∀ v, Tendsto (fun i => testError i v) f (𝓝 0)) :
    let a := fun i => 10 * (d i + C * normalCost I l₀ (ε i) (θ i))
    ∃ (w ξ : ι → ℝ) (K : ι → ℕ),
      let r := fun i => budget (fun _ : S => a i) (fun _ => a i) (w i)
      let e := fun i => ∑ v, Real.exp (w i) *
        (((rel v).length : ℝ)^2 * (4 * r i) + 4 * testError i v)
      let B := fun i => coeff R κ z (K i) * e i + tailCost S κ (K i)
      (∀ i, 0 < w i) ∧ (∀ i, 0 < ξ i) ∧ (∀ i, K i ≤ k i) ∧
      Tendsto w f (𝓝 0) ∧ Tendsto ξ f (𝓝 0) ∧ Tendsto K f atTop ∧
      Tendsto (fun i => Real.exp (w i)) f (𝓝 1) ∧
      Tendsto r f (𝓝 0) ∧ Tendsto e f (𝓝 0) ∧ Tendsto B f (𝓝 0) ∧
      Tendsto (fun i => Real.exp (w i) * B i) f (𝓝 0) ∧
      Tendsto (fun i => Real.exp (w i) * B i / ξ i) f (𝓝 0) ∧
      Tendsto (fun i => 4 * (r i + Real.exp (w i) * B i)) f (𝓝 0) := by
  intro a
  have ha := transport_zero I l₀ C hd hε hθ
  obtain ⟨w, hp, hw, hexp, hr⟩ := Scales.uniform_budget S hk ha ha
  have he := relator_zero rel hexp hr htest
  obtain ⟨K, hle, hK, hB⟩ := edit_zero R z hκ hκ' hk he
  have hm := hexp.mul hB
  rw [mul_zero] at hm
  refine ⟨w, _, K, hp, fun i => Scales.width_pos (k i) _, hle,
    hw, Scales.width_zero hk hm, hK, hexp, hr, he, hB, hm, Scales.div_width_zero k hm, ?_⟩
  simpa only [zero_add, mul_zero] using (hr.add hm).const_mul 4

end Sec7.PartitionRates
