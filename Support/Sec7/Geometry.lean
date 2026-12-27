import Support.Sec7.Transfer
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Real Hilbert geometry for the *same* normalized matrix trace as in
the finite transfer theorem. Use the Frobenius norm only locally. -/
noncomputable section
open Finset
open scoped Matrix.Norms.Frobenius
namespace Sec7.Geometry

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

lemma trace_smul (a : ℝ) (x : M) : (matrixTrace n).τ (a • x) = a * (matrixTrace n).τ x := by
  change (a • x).trace.re / _ = a * (x.trace.re / _)
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_div_assoc]

lemma Q_smul (a : ℝ) (x : M) : (matrixTrace n).Q (a • x) = a^2 * (matrixTrace n).Q x := by
  unfold Tr.Q
  rw [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul]
  ring

def dot (x y : M) := (matrixTrace n).τ (star x * y)
lemma dot_symm (x y : M) : dot x y = dot y x := by
  unfold dot
  rw [← matrixTrace_star n (star x * y), star_mul, star_star]
lemma sub_sq (x y : M) : (matrixTrace n).Q (x-y) = (matrixTrace n).Q x + (matrixTrace n).Q y - 2 * dot x y := by
  have h := dot_symm x y
  simp only [dot, Tr.Q, star_sub, mul_sub, sub_mul, map_sub] at h ⊢
  linarith
lemma dot_smul (x y : M) (a : ℝ) : dot x (a • y) = a * dot x y := by
  rw [dot, mul_smul_comm, trace_smul, dot]

lemma Q_frob (x : M) : (matrixTrace n).Q x = ‖x‖^2 / (Fintype.card n:ℝ) := by
  change (star x * x).trace.re / _ = _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Real.rpow_two, Complex.sq_norm, Complex.normSq_apply]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma continuous_Q : Continuous ((matrixTrace n).Q) := by
  simp_rw [show (matrixTrace n).Q = (fun x => ‖x‖ ^ 2 / (Fintype.card n:ℝ)) from funext Q_frob]
  exact (continuous_norm.pow 2).div_const _

lemma closest (s : Set M) (hc : IsClosed s) (hne : s.Nonempty) (x : M) :
    ∃ z ∈ s, ∀ w ∈ s, (matrixTrace n).Q (x-z) ≤ (matrixTrace n).Q (x-w) := by
  letI : ProperSpace M := FiniteDimensional.proper ℂ _
  obtain ⟨z,hz,he⟩ := hc.exists_infDist_eq_dist hne x
  refine ⟨z,hz,fun w hw => ?_⟩
  have h : dist x z ≤ dist x w := he.ge.trans (Metric.infDist_le_dist_of_mem hw)
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [Q_frob, Q_frob]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity)

def mid (x y : M) : M := (1/2 : ℝ) • (x+y)
lemma mid_eq (x y : M) :
    (matrixTrace n).Q (mid x y) = ((matrixTrace n).Q x + (matrixTrace n).Q y) / 2 - (matrixTrace n).Q (x-y) / 4 := by
  rw [mid, Q_smul]
  linarith only [(matrixTrace n).para x y]

lemma mid_le (x y : M) {R : ℝ} (hx : (matrixTrace n).Q x ≤ R) (hy : (matrixTrace n).Q y ≤ R) :
    (matrixTrace n).Q (mid x y) ≤ R := by
  rw [mid_eq]
  linarith [(matrixTrace n).nn (x-y)]

omit [Fintype n] [DecidableEq n] in
lemma mid_sub (x y z : M) : mid x y - z = mid (x-z) (y-z) := by unfold mid; module

lemma mid_unique [Nonempty n] (x y : M)
    (h : (matrixTrace n).Q x ≤ (matrixTrace n).Q (mid x y)) (e : (matrixTrace n).Q x = (matrixTrace n).Q y) : x = y := by
  have hs : (matrixTrace n).Q (x-y) ≤ 0 := by linarith [mid_eq x y]
  rw [Q_frob] at hs
  by_contra hn
  exact (not_lt_of_ge hs) (div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)
    (Nat.cast_pos.mpr Fintype.card_pos))

end Sec7.Geometry
