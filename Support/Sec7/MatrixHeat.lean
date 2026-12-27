import Support.Sec7.Certificate
import Support.Sec7.Geometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The concrete matrix Hilbert space uses vectorization rescaled by √dimension.
All quadratic errors are for the normalized matrix trace. -/

noncomputable section
open Finset
open scoped Matrix.Norms.Frobenius InnerProductSpace
namespace Sec7.MatrixHeat
open Certificate Geometry
variable {n S I J : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "M" => Matrix n n ℂ
local notation "V" => EuclideanSpace ℂ (n × n)
local notation "Q" => Tr.Q (matrixTrace n)

def coords : V ≃ₗ[ℝ] M where
  toFun v := Real.sqrt (Fintype.card n) • Matrix.of (fun i j => v (i,j))
  invFun a := WithLp.toLp 2 (fun ij =>
    (Real.sqrt (Fintype.card n))⁻¹ • a ij.1 ij.2)
  left_inv := by
    intro v
    ext ⟨i,j⟩
    change (Real.sqrt (Fintype.card n))⁻¹ • (Real.sqrt (Fintype.card n) • v (i,j)) = _
    rw [inv_smul_smul₀ (by positivity)]
  right_inv := by
    intro a
    ext i j
    change Real.sqrt (Fintype.card n) • ((Real.sqrt (Fintype.card n))⁻¹ • a i j) = _
    rw [smul_inv_smul₀ (by positivity)]
  map_add' := by
    intro x y
    ext i j
    exact smul_add (Real.sqrt (Fintype.card n)) (x (i,j)) (y (i,j))
  map_smul' := by
    intro r x
    ext i j
    exact smul_comm (Real.sqrt (Fintype.card n)) r (x (i,j))

theorem coords_norm (v : V) : Q (coords v) = ‖v‖ ^ 2 := by
  let a : M := Matrix.of fun i j => v (i,j)
  change Q (Real.sqrt (Fintype.card n) • a) = _
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Q_smul, Real.sq_sqrt (by positivity), Q_frob, mul_div_cancel₀ _ hn,
    Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Real.rpow_two]
  rfl

def action (U : FreeGroup S →* M) : FreeGroup S →* Module.End ℝ V where
  toFun w :=
    { toFun := fun v => coords.symm (U w * coords v * star (U w))
      map_add' := by intro x y; rw [map_add, mul_add, add_mul, map_add]
      map_smul' := by
        intro r x
        rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul]
        rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    change coords.symm (U 1 * coords x * star (U 1)) = x
    simp
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro x
    change coords.symm (U (a*b) * coords x * star (U (a*b))) =
      coords.symm (U a * coords (coords.symm (U b * coords x * star (U b))) * star (U a))
    rw [LinearEquiv.apply_symm_apply, map_mul U a b, star_mul]
    simp only [mul_assoc]

theorem action_coords (U : FreeGroup S →* M) (w : FreeGroup S) (v : V) :
    coords (action U w v) = U w * coords v * star (U w) :=
  LinearEquiv.apply_symm_apply _ _

variable [Fintype I] [Nonempty I]

def avg (a : I → M) : M := (Fintype.card I : ℝ)⁻¹ • ∑ i, a i

theorem avg_bound (a : I → M) (b : M) (ha : ∀ i, Q (a i) ≤ Q b) :
    Q (avg a) ≤ Q b := by
  have hn : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hi : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnrm (i : I) : ‖a i‖ ≤ ‖b‖ := by
    have h := ha i
    rw [Q_frob, Q_frob, div_le_div_iff_of_pos_right hn] at h
    exact le_of_sq_le_sq h (norm_nonneg _)
  rw [Q_frob, Q_frob, div_le_div_iff_of_pos_right hn,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), avg, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hi), inv_mul_le_iff₀ hi]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => hnrm i)

theorem avg_contract (a : I → M) (ha : ∀ i, Contract (matrixTrace n) (a i)) :
    Contract (matrixTrace n) (avg a) := by
  intro b
  constructor
  · rw [avg, smul_mul_assoc, sum_mul]
    exact avg_bound (fun i => a i * b) b (fun i => (ha i b).1)
  · rw [avg, mul_smul_comm, mul_sum]
    exact avg_bound (fun i => b * a i) b (fun i => (ha i b).2)

omit [Nonempty n] in
theorem mid_contract {a b : M} (ha : Contract (matrixTrace n) a)
    (hb : Contract (matrixTrace n) b) : Contract (matrixTrace n) (mid a b) := by
  intro c
  constructor
  · rw [mid, smul_mul_assoc, add_mul]
    exact mid_le _ _ (ha c).1 (hb c).1
  · rw [mid, mul_smul_comm, mul_add]
    exact mid_le _ _ (ha c).2 (hb c).2

/-- The actual lazy matrix average. -/
def step (U : FreeGroup S →* M) (u : I → FreeGroup S) (a : M) : M :=
  mid a (avg (I := I) (fun i : I => (U (u i)) * a * star (U (u i))))

theorem step_contract (U : FreeGroup S →* M) (u : I → FreeGroup S) (hu : ∀ w, Un (U w)) {a : M}
    (ha : Contract (matrixTrace n) a) :
    Contract (matrixTrace n) (step U u a) :=
  mid_contract ha (avg_contract (I := I) (fun i => U (u i) * a * star (U (u i)))
    fun i => ha.conjugate (hu (u i)))

theorem step_coords (U : FreeGroup S →* M) (u : I → FreeGroup S) (v : V) :
    coords (v - ev (action U) (lazyD u) v) = step U u (coords v) := by
  have hI : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : (2 * (Fintype.card I : ℝ))⁻¹ * (Fintype.card I : ℝ) = 1/2 := by
    rw [mul_comm 2, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hI, mul_one, one_div]
  rw [ev_lazy, map_sub, map_smul, map_sum]
  simp only [map_sub, action_coords, sum_sub_distrib, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, he]
  rw [step, mid, avg, mul_comm 2, mul_inv_rev, ← one_div (2:ℝ)]
  module

/-- The orbit is defined in actual matrices, starting at any contraction. -/
def heat (U : FreeGroup S →* M) (u : I → FreeGroup S) (a : M) : ℕ → M
  | 0 => a
  | k+1 => step U u (heat U u a k)

theorem heat_contract (U : FreeGroup S →* M) (u : I → FreeGroup S) (hu : ∀ w, Un (U w)) {a : M}
    (ha : Contract (matrixTrace n) a) (k : ℕ) :
    Contract (matrixTrace n) (heat U u a k) := by
  induction k with
  | zero => exact ha
  | succ k ih => exact step_contract U u hu ih

def path (U : FreeGroup S →* M) (u : I → FreeGroup S) (a : M) (i : ℕ) : V := coords.symm (heat U u a i)

theorem path_step (U : FreeGroup S →* M) (u : I → FreeGroup S) (a : M) (i : ℕ) :
    path U u a (i+1) = path U u a i - ev (action U) (lazyD u) (path U u a i) := by
  apply coords.injective
  rw [step_coords]
  simp only [path, LinearEquiv.apply_symm_apply, heat]

omit [Nonempty I] in
theorem path_distance (U : FreeGroup S →* M) (u : I → FreeGroup S) (a : M) (i j : ℕ) :
    dist (path U u a i) (path U u a j) ^ 2 = Q (heat U u a i - heat U u a j) := by
  rw [dist_eq_norm, ← coords_norm, map_sub]
  simp only [path, LinearEquiv.apply_symm_apply]

variable [Fintype J] {R : Set (FreeGroup S)} {κ ε : ℝ}
    {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

/-- The concrete smoothing theorem. Only the initial point must be a contraction.
The algebraic input is a sum-of-squares identity in the quotient group algebra. -/
theorem matrix_orbit (U : FreeGroup S →* M) (u : I → FreeGroup S) (hu : ∀ w, Un (U w))
    (hε : 0 ≤ ε) (hrel : ∀ w ∈ R, Q (U w - 1) ≤ ε ^ 2)
    (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    (hz : SOS R (lazyD u) κ z) (a : M) (ha : Contract (matrixTrace n) a) :
    Sec7.Smooth.Orbit (path U u a)
      (fun i => ⟪path U u a i, ev (action U) (lazyD u) (path U u a i)⟫_ℝ)
      κ (Certificate.cost R (residual R (lazyD u) κ z) * (2 * ε)) := by
  have ht : Q 1 = 1 := by simp [Tr.Q, matrixTrace_one]
  refine conjugation_orbit (matrixTrace n) ht coords.toLinearMap.toAddMonoidHom
    coords_norm U hu (action_coords U) hε hrel u σ hs hz _ (path_step U u a) ?_
  intro i
  change Contract _ (coords (coords.symm (heat U u a i)))
  rw [LinearEquiv.apply_symm_apply]
  exact heat_contract U u hu ha i


end Sec7.MatrixHeat
