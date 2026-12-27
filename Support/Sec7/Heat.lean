import Support.Sec7.Uniform
import Support.Sec7.Smooth

/-! A route to the limiting gap directly from the same heat orbits used
to control long words. Only qualitative internality is needed to pass
from limiting commutation to the coordinate subalgebras. -/
noncomputable section
open Filter Topology Finset
namespace Sec7.Geometry
universe u v
variable {S : Type*} [Fintype S]

def heatConstant (κ : ℝ) : ℝ := 2 / (1 - Real.sqrt (1-κ))^2
def heatFloor (κ δ : ℝ) (k : ℕ) : ℝ := 2 * (k:ℝ)^2 * (δ/κ)
def heatCost (S : Type*) [Fintype S] (κ δ : ℝ) (k : ℕ) : ℝ :=
  4 * Fintype.card S * ((1-κ)^k + δ/κ)

section Finite
variable {n : Type u} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
local notation "Q" => Tr.Q (matrixTrace n)

def HeatBounds (g : S → M) (ψ : M →+ M) (C η ρ : ℝ) : Prop :=
  ∀ x, Ball x → Ball (ψ x) ∧ Q (x - ψ x) ≤ η + C * cost (matrixTrace n) g x ∧
    cost (matrixTrace n) g (ψ x) ≤ ρ

/-- A Hilbert-space orbit with the two endpoint energy identities, trace
metric and preservation of the unit ball yields all the required bounds. -/
theorem heat_of_orbits {X : Type*} [PseudoMetricSpace X]
    (g : S → M) (ψ : M →+ M) (κ δ : ℝ) (k : ℕ)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hd : 0 ≤ δ)
    (h : ∀ x, Ball x → Ball (ψ x) ∧
      ∃ (y : ℕ → X) (E : ℕ → ℝ), Smooth.Orbit y E κ δ ∧
        E 0 ≤ 1 ∧ E 0 ≤ cost (matrixTrace n) g x ∧
        cost (matrixTrace n) g (ψ x) ≤ 4 * Fintype.card S * E k ∧
        Q (x - ψ x) = dist (y k) (y 0) ^ 2) :
    HeatBounds g ψ (heatConstant κ) (heatFloor κ δ k) (heatCost S κ δ k) := by
  intro x hx
  obtain ⟨hb,y,E,ho,h1,h0,he,hq⟩ := h x hx
  refine ⟨hb, ?_, ?_⟩
  · have hden : 0 < 1 - Real.sqrt (1 - κ) :=
      sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
    let a := Real.sqrt (E 0) / (1 - Real.sqrt (1 - κ))
    let b := (k:ℝ) * Real.sqrt (δ / κ)
    have ha : a^2 = E 0 / (1 - Real.sqrt (1 - κ))^2 := by
      unfold a; rw [div_pow, Real.sq_sqrt (ho.nonneg 0)]
    have hb' : b^2 = (k:ℝ)^2 * (δ / κ) := by
      unfold b; rw [mul_pow, Real.sq_sqrt (div_nonneg hd hk.le)]
    have hm : dist (y k) (y 0) ≤ a+b := ho.displacement hk hk' hd k
    have hd2 := pow_le_pow_left₀ dist_nonneg hm 2
    rw [hq]
    calc
      _ ≤ 2 * b^2 + 2 * a^2 := by nlinarith only [hd2, sq_nonneg (a-b)]
      _ = heatFloor κ δ k + heatConstant κ * E 0 := by
        rw [ha,hb',heatFloor,heatConstant]; ring
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left h0 (by unfold heatConstant; positivity))
  · exact he.trans (mul_le_mul_of_nonneg_left ((ho.energy hk hk' hd k).trans
      (add_le_add (mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hk') _) h1)
        le_rfl)) (by positivity))

end Finite

section Varying
variable {ι : Type v} {f : Filter ι} {k : ι → ℕ} {δ : ι → ℝ} {κ : ℝ}

theorem heat_rates (hk : 0 < κ) (hk' : κ ≤ 1) (hn : Tendsto k f atTop)
    (hδ : Smooth.Rapid f k δ) :
    Tendsto (fun i => heatFloor κ (δ i) (k i)) f (𝓝 0) ∧
      Smooth.Rapid f k (fun i => heatCost S κ (δ i) (k i)) := by
  constructor
  · simpa only [heatFloor, mul_assoc, mul_zero] using
      ((hδ.div_const κ) 2).const_mul 2
  · intro j
    have hr := (Smooth.rapid_geometric hn (sub_nonneg.mpr hk') (sub_lt_self 1 hk)).add
      (hδ.div_const κ)
    simpa only [heatCost, mul_left_comm (4 * (Fintype.card S:ℝ)), mul_zero] using
      (hr j).const_mul (4 * (Fintype.card S:ℝ))

variable {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (g : ∀ i, S → Matrix (n i) (n i) ℂ)
    (ψ : ∀ i, Matrix (n i) (n i) ℂ →+ Matrix (n i) (n i) ℂ)
    {C : ℝ} {η ρ : ι → ℝ}

theorem gap_from_heat (hb : ∀ i, HeatBounds (g i) (ψ i) C (η i) (ρ i))
    (he : Tendsto η f (𝓝 0)) (hr : Tendsto ρ f (𝓝 0)) :
    LimitGap f g C := by
  intro x hx
  refine ⟨fun i => ψ i (x i), fun i => (hb i _ (hx i)).1, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun i => cost_nn _ _ _) (fun i => (hb i _ (hx i)).2.2)
  · intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
    exact (hb i _ (hx i)).2.1.trans (add_le_add hi.le le_rfl)

variable [∀ i, Nonempty (n i)] (B : ∀ i, StarSubalgebra ℂ (Matrix (n i) (n i) ℂ))

theorem center_from_heat (hC : 0 ≤ C) (lift : Lifts f B g)
    (hb : ∀ i, HeatBounds (g i) (ψ i) C (η i) (ρ i))
    (he : Tendsto η f (𝓝 0)) (hr : Tendsto ρ f (𝓝 0)) :
    Tendsto (fun i => slack (B i) (g i) C) f (𝓝 0) ∧
    ∀ i, ∃ (α : Type u) (_ : Fintype α) (E : Resolution α (Matrix (n i) (n i) ℂ)),
      Atoms (B i) E ∧ CenterBound E (matrixTrace (n i)) (g i)
        (units (B i)) (slack (B i) (g i) C) C := by
  refine ⟨slack_vanishes _ _ _ _ hC lift (gap_from_heat g ψ hb he hr), fun i => ?_⟩
  obtain ⟨α, ia, E, ha⟩ := exists_atoms (B i)
  exact ⟨α,ia,E,ha,center_bound _ _ ha _ _ _ (approximation_slack _ _ _ hC)⟩

end Varying
end Sec7.Geometry
