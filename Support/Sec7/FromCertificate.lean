import Support.Sec7.MatrixHeat
import Support.Sec7.Assembly
import Support.Sec7.Heat

/-! From a fixed group algebra identity and a family of unitary assignments
to the center inequality. There is no assumed finite matrix spectral gap. -/
noncomputable section
open Finset Filter Topology
open scoped InnerProductSpace
namespace Sec7.MatrixHeat
open Geometry Certificate

universe u
variable {n : Type u} {S I J : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype I] [Nonempty I]
local notation "M" => Matrix n n ℂ
local notation "V" => EuclideanSpace ℂ (n × n)
local notation "Q" => Tr.Q (matrixTrace n)

omit [Nonempty n] in
lemma two_sided (a : M) (ha : Ball a) : Contract (matrixTrace n) a := by
  have h (b : M) : Q (star a * b) ≤ Q b := by
    have hp := (matrixTrace n).nn (b - a * (star a * b))
    have he : dot b (a * (star a * b)) = Q (star a * b) := by
      simp only [dot, Tr.Q, star_mul, star_star, mul_assoc]
    rw [Geometry.sub_sq, he] at hp
    linarith only [hp, ha (star a * b)]
  intro b
  refine ⟨ha b, ?_⟩
  rw [← (matrixTrace n).Q_star (b*a), star_mul, ← (matrixTrace n).Q_star b]
  exact h _

variable (U : FreeGroup S →* Matrix n n ℂ) (u : I → FreeGroup S)

def operator (k : ℕ) : M →+ M where
  toFun a := heat U u a k
  map_zero' := by
    induction k with
    | zero => rfl
    | succ k ih => simp [heat, ih, step, avg, mid]
  map_add' a b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [heat, ih, step, avg, mid, mul_add, add_mul, sum_add_distrib, smul_add]
      abel

lemma action_iso (hu : ∀ w, Un (U w)) (w : FreeGroup S) (v : V) :
    ‖action U w v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← coords_norm, ← coords_norm, action_coords, Q_ad (hu w)]

lemma trace_energy (hu : ∀ w, Un (U w)) (a : M) (k : ℕ) :
    4 * (Fintype.card I:ℝ) *
      ⟪path U u a k, ev (action U) (lazyD u) (path U u a k)⟫_ℝ =
        Sec7.cost (matrixTrace n) (fun i => U (u i)) (heat U u a k) := by
  rw [lazy_energy (action_iso U hu)]
  refine sum_congr rfl fun i _ => ?_
  rw [← coords_norm, map_sub, action_coords, path, LinearEquiv.apply_symm_apply,
    cost_swap (matrixTrace n) (heat U u a k), bracket,
    ← (matrixTrace n).un_right (hu (u i)) (_ - heat U u a k), sub_mul,
    mul_assoc (_ * heat U u a k), (hu (u i)).left, mul_one]

variable [Fintype J] {R : Set (FreeGroup S)} {κ ε : ℝ}
    {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

theorem bounds (hu : ∀ w, Un (U w))
    (hε : 0 ≤ ε) (hrel : ∀ w ∈ R, Q (U w - 1) ≤ ε ^ 2)
    (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1) (k : ℕ) :
    let δ := Certificate.cost R (residual R (lazyD u) κ z) * (2 * ε)
    HeatBounds (fun i => U (u i)) (operator U u k) (heatConstant κ)
      (heatFloor κ δ k) (heatCost I κ δ k) := by
  intro δ
  have hd : 0 ≤ δ := mul_nonneg (Certificate.cost_nonneg _ _) (by positivity)
  apply heat_of_orbits (X := V) _ _ _ _ _ hk hk' hd
  intro a ha
  have hc := two_sided _ ha
  refine ⟨fun b => (heat_contract U u hu hc k b).1, path U u a,
    fun i => ⟪path U u a i, ev (action U) (lazyD u) (path U u a i)⟫_ℝ,
    matrix_orbit U u hu hε hrel σ hs hz a hc, ?_, ?_, (trace_energy U u hu a k).ge, ?_⟩
  · refine (lazy_form (action_iso U hu) u _).2.trans ?_
    rw [← coords_norm, path, LinearEquiv.apply_symm_apply, heat]
    exact ball_one a ha
  · have h1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    have hv := trace_energy U u hu a 0
    rw [heat] at hv
    exact (le_mul_of_one_le_left (lazy_form (action_iso U hu) u _).1
      (show (1:ℝ) ≤ 4 * Fintype.card I by linarith)).trans_eq hv
  · rw [path_distance, show heat U u a 0 = a from rfl, Tr.Q_sub_swap]
    rfl

section Sequence
variable {ι : Type*} {f : Filter ι}
  {m : ι → Type u} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]

/-- The center estimate and all rates used to round matrix words, from
the fixed quotient certificate, original relator bounds and the two
bounded-sequence consequences of internality. The finite commutant need
not be a good approximation to the limiting commutant. -/
theorem center_from_certificate
    (B : ∀ i, StarSubalgebra ℂ (Matrix (m i) (m i) ℂ))
    (W : ∀ i, FreeGroup S →* Matrix (m i) (m i) ℂ) (hW : ∀ i w, Un (W i w))
    (σ : Equiv.Perm I) (hs : ∀ j, u (σ j) = (u j)⁻¹)
    (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    {k : ι → ℕ} (hn : Tendsto k f atTop) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    (hr : Smooth.Rapid f k e)
    (hrel : ∀ i w, w ∈ R → (matrixTrace (m i)).Q (W i w - 1) ≤ (e i)^2)
    (lift : Lifts f B (fun i j => W i (u j)))
    (inc : CentralInLimit B (fun i j => W i (u j)) f) :
    let g := fun i j => W i (u j)
    let ψ := fun i => operator (W i) u (k i)
    let C := heatConstant κ
    ∃ (η ρ : ι → ℝ), Tendsto η f (𝓝 0) ∧ Smooth.Rapid f k ρ ∧
      (∀ i, HeatBounds (g i) (ψ i) C (η i) (ρ i)) ∧
      Tendsto (fun i => slack (B i) (g i) C) f (𝓝 0) ∧
      Tendsto (fun i => initialError (B i) (g i)) f (𝓝 0) ∧
      Tendsto (fun i => η i + C * initialError (B i) (g i)) f (𝓝 0) ∧
      ∀ i, ∃ (α : Type u) (_ : Fintype α)
        (E : Resolution α (Matrix (m i) (m i) ℂ)),
          Atoms (B i) E ∧ CenterBound E (matrixTrace (m i)) (g i)
            (units (B i)) (slack (B i) (g i) C) C := by
  intro g ψ C
  let A := Certificate.cost R (residual R (lazyD u) κ z)
  let δ := fun i => A * (2 * e i)
  let η := fun i => heatFloor κ (δ i) (k i)
  let ρ := fun i => heatCost I κ (δ i) (k i)
  have hd : Smooth.Rapid f k δ := by
    intro j
    have hh := (hr j).const_mul (A * 2)
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun i => by unfold δ; ring)
  have hb (i) : HeatBounds (g i) (ψ i) C (η i) (ρ i) :=
    bounds (W i) u (hW i) (he i) (hrel i) σ hs hz hk hk' (k i)
  obtain ⟨hη,hρ⟩ := heat_rates (S := I) hk hk' hn hd
  have hzero : Tendsto ρ f (𝓝 0) := by simpa only [pow_zero, one_mul] using hρ 0
  have hC : 0 ≤ C := by unfold C heatConstant; positivity
  obtain ⟨h1,h2,h3⟩ :=
    qualitative_errors B g (fun i j => hW i (u j)) lift inc ψ hC hb hη hzero
  exact ⟨η,ρ,hη,hρ,hb,h1,h2,h3,(center_from_heat g ψ B hC lift hb hη hzero).2⟩
end Sequence
end Sec7.MatrixHeat
