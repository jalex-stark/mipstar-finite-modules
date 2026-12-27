import Support.Sec7.BadSet
import Support.Sec7.Partition
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The permutation action and its directed graph

Use the counting Hilbert space of a finite bin. The graph has one directed
arc per point and formal generator, including loops and repeated arcs.
-/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Sec7.LocalGap
open Certificate

variable {S A I : Type*} [Fintype A]
variable (π : FreeGroup S →* Equiv.Perm A)
local notation "V" => EuclideanSpace ℝ A

/-- On delta functions this is forward transport. -/
def act : FreeGroup S →* Module.End ℝ V where
  toFun w :=
    { toFun := fun x => WithLp.toLp 2 (fun a => x ((π w).symm a))
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  map_one' := by
    ext x a
    change x ((π 1).symm a) = x a
    rw [map_one]
    rfl
  map_mul' := by
    intro g h
    ext x a
    change x ((π (g*h)).symm a) = x ((π h).symm ((π g).symm a))
    rw [map_mul]
    rfl

@[simp] theorem act_apply (g : FreeGroup S) (x : V) (a : A) :
    act π g x a = x ((π g).symm a) := rfl

theorem count_norm (x : V) : ‖x‖ ^ 2 = ∑ a, x a ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem act_iso (g : FreeGroup S) (x : V) : ‖act π g x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [count_norm, count_norm]
  exact Equiv.sum_comp (π g).symm (fun a => x a ^ 2)

variable [DecidableEq A]

def indicator (T : Finset A) : V := WithLp.toLp 2 (fun a => if a ∈ T then 1 else 0)

omit [Fintype A] in
@[simp] theorem indicator_apply (T : Finset A) (a : A) :
    indicator T a = if a ∈ T then 1 else 0 := rfl

theorem indicator_norm (T : Finset A) : ‖indicator T‖ ^ 2 = T.card := by
  have he : univ.filter (fun a => a ∈ T) = T := by ext; simp
  rw [count_norm]
  simp only [indicator_apply, ite_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
    sum_boole, he]

theorem indicator_distance (T : Finset A) (x : V) :
    ∑ a, (x a - (if a ∈ T then 1 else 0)) ^ 2 = dist x (indicator T) ^ 2 := by
  rw [dist_eq_norm, count_norm]
  rfl

variable [Fintype I] (u : I → FreeGroup S)

def weight (a b : A) : ℝ := ∑ i, if π (u i) a = b then 1 else 0

omit [Fintype A] in
theorem weight_nn (a b : A) : 0 ≤ weight π u a b :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem row (a : A) : ∑ b, weight π u a b = (Fintype.card I : ℝ) := by
  unfold weight
  rw [sum_comm]
  simp

theorem col (b : A) : ∑ a, weight π u a b = (Fintype.card I : ℝ) := by
  unfold weight
  rw [sum_comm]
  simp [Equiv.apply_eq_iff_eq_symm_apply]

theorem arcs (f : A → A → ℝ) :
    ∑ a, ∑ b, weight π u a b * f a b = ∑ i, ∑ a, f a (π (u i) a) := by
  simp only [weight, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm (f := fun i a => f a (π (u i) a))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp

/-- The Dirichlet form for this permutation model. -/
def energy (x : V) : ℝ := ⟪x, ev (act π) (lazyD u) x⟫_ℝ

variable [Nonempty I]

theorem edge_energy (x : V) :
    ∑ a, ∑ b, weight π u a b * (x a - x b) ^ 2 =
      4 * (Fintype.card I : ℝ) * energy π u x := by
  rw [arcs π u (fun a b => (x a - x b) ^ 2), energy, lazy_energy (act_iso π)]
  refine sum_congr rfl fun i _ => ?_
  rw [count_norm, ← Equiv.sum_comp (π (u i))
    (fun b => (act π (u i) x - x) b ^ 2)]
  refine sum_congr rfl fun a _ => ?_
  change (x a - x (π (u i) a)) ^ 2 =
    (x ((π (u i)).symm (π (u i) a)) - x (π (u i) a)) ^ 2
  rw [Equiv.symm_apply_apply]

theorem cut_energy (T : Finset A) :
    4 * (Fintype.card I : ℝ) * energy π u (indicator T) = Peel.cut (weight π u) T := by
  rw [← edge_energy, Peel.cut]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [ha, hb]


end Sec7.LocalGap
