import Support.Sec7.Smooth
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Directed cut energy and finite-time smoothing

All sums use counting measure. Loops, parallel arcs and real weights are allowed.
Only the two marginal conditions are used, so symmetry of the weights is optional.
The local gap is required strictly before the final iterate.
-/

noncomputable section
open Finset

namespace Sec7.CutEnergy

section Directed

variable {A : Type*} [Fintype A]

/-- Cauchy–Schwarz on the ordered pairs, using the two factors of a
difference of squares. The identity also covers zero edge weights. -/
theorem edge_cauchy (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y) (g : A → ℝ) :
    (∑ x, ∑ y, w x y * |g x ^ 2 - g y ^ 2|) ^ 2 ≤
      (∑ x, ∑ y, w x y * (g x - g y) ^ 2) *
        (∑ x, ∑ y, w x y * (g x + g y) ^ 2) := by
  let u := fun e : A × A => w e.1 e.2 * (g e.1 - g e.2) ^ 2
  let v := fun e : A × A => w e.1 e.2 * (g e.1 + g e.2) ^ 2
  let r := fun e : A × A => w e.1 e.2 * |g e.1 ^ 2 - g e.2 ^ 2|
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul (univ : Finset (A × A))
    (r := r) (f := u) (g := v)
    (fun i _ => mul_nonneg (hw _ _) (sq_nonneg _))
    (fun i _ => mul_nonneg (hw _ _) (sq_nonneg _))
    (by
      intro i _
      dsimp only [u, v, r]
      rw [mul_pow, sq_abs]
      ring)
  simpa only [Fintype.sum_prod_type, u, v, r] using cs

/-- Both marginals contribute equally to the upper bound on the sum factor. -/
theorem sum_factor (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y) (g : A → ℝ)
    (q : ℝ) (hr : ∀ x, ∑ y, w x y = q) (hc : ∀ y, ∑ x, w x y = q) :
    (∑ x, ∑ y, w x y * (g x + g y) ^ 2) ≤ 4 * q * ∑ x, g x ^ 2 := by
  have row : (∑ x, ∑ y, w x y * (2 * g x ^ 2)) = 2 * q * ∑ x, g x ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, hr]
    ring
  have col : (∑ x, ∑ y, w x y * (2 * g y ^ 2)) = 2 * q * ∑ x, g x ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, hc]
    ring
  calc
    _ ≤ ∑ x, ∑ y, (w x y * (2 * g x ^ 2) + w x y * (2 * g y ^ 2)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (g x - g y)]) (hw x y)
    _ = _ := by simp only [sum_add_distrib, row, col]; ring

/-- The variation bound for a directed regular graph. In the application
M is the starting set's size and a is the geometric factor r^K. -/
theorem variation (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y) (g : A → ℝ)
    {q M a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hr : ∀ x, ∑ y, w x y = q) (hc : ∀ y, ∑ x, w x y = q)
    (hg : ∑ x, g x ^ 2 ≤ M)
    (he : ∑ x, ∑ y, w x y * (g x - g y) ^ 2 ≤ 4 * q * a ^ 2 * M) :
    (∑ x, ∑ y, w x y * |g x ^ 2 - g y ^ 2|) ≤ 4 * q * a * M := by
  have hm : 0 ≤ M := (sum_nonneg fun x _ => sq_nonneg _).trans hg
  have hs := (sum_factor w hw g q hr hc).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine (edge_cauchy w hw g).trans ?_
  have hn : 0 ≤ ∑ x, ∑ y, w x y * (g x + g y) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hw x y) (sq_nonneg _)
  exact (mul_le_mul he hs hn (by positivity)).trans_eq (by ring)

/-- Explicit geometric version with the cardinality of the starting set. -/
theorem cut_energy (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y) (g : A → ℝ)
    (T : Finset A) (K : ℕ) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hrow : ∀ x, ∑ y, w x y = q) (hcol : ∀ y, ∑ x, w x y = q)
    (hg : ∑ x, g x ^ 2 ≤ (T.card : ℝ))
    (he : ∑ x, ∑ y, w x y * (g x - g y) ^ 2 ≤ 4 * q * r ^ (2 * K) * (T.card : ℝ)) :
    (∑ x, ∑ y, w x y * |g x ^ 2 - g y ^ 2|) ≤ 4 * q * r ^ K * (T.card : ℝ) := by
  rw [Nat.mul_comm 2 K, pow_mul] at he
  exact variation w hw g hq (pow_nonneg hr _) hrow hcol hg he

end Directed

section Local

variable {X : Type*} [PseudoMetricSpace X]

/-- Apply the global displacement theorem on a path stopped after K steps.
The auxiliary energy is zero from K onward. The true terminal energy is
bounded separately, so no spectral hypothesis beyond the local window is used. -/
theorem local_smoothing (x : ℕ → X) (E : ℕ → ℝ) (K : ℕ)
    {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1)
    (hn : ∀ i ≤ K, 0 ≤ E i)
    (hloss : ∀ i < K, E (i + 1) + dist (x (i + 1)) (x i) ^ 2 ≤ E i)
    (hgap : ∀ i < K, κ * E i ≤ dist (x (i + 1)) (x i) ^ 2) :
    E K ≤ (1 - κ) ^ K * E 0 ∧
    dist (x K) (x 0) ≤ Real.sqrt (E 0) / (1 - Real.sqrt (1 - κ)) := by
  have decay (t : ℕ) (ht : t ≤ K) : E t ≤ (1 - κ) ^ t * E 0 := by
    induction t with
    | zero => simp
    | succ i ih =>
      have hi : i < K := ht
      have h := mul_le_mul_of_nonneg_left (ih hi.le) (sub_nonneg.mpr hk')
      rw [pow_succ]
      linarith only [h, hloss i hi, hgap i hi]
  refine ⟨decay K le_rfl, ?_⟩
  let y := fun i => x (min i K)
  let F := fun i => if i < K then E i else 0
  have hF (i : ℕ) (hi : i ≤ K) : F i ≤ E i := by
    unfold F
    split
    · exact le_rfl
    · exact hn i hi
  have orbit : Sec7.Smooth.Orbit y F κ 0 := by
    constructor
    · intro i
      unfold F
      split
      · next hi => exact hn i hi.le
      · exact le_rfl
    · intro i
      by_cases hi : i < K
      · have hs := hF (i + 1) hi
        have hy : y (i + 1) = x (i + 1) := by
          simp [y, min_eq_left (Nat.succ_le_of_lt hi)]
        have hy' : y i = x i := by simp [y, min_eq_left hi.le]
        rw [hy, hy', show F i = E i by simp [F, hi]]
        linarith only [hs, hloss i hi]
      · have h' : K ≤ i := le_of_not_gt hi
        simp [y, F, hi, min_eq_right h', min_eq_right (Nat.le_succ_of_le h'),
          not_lt_of_ge (Nat.le_succ_of_le h')]
    · intro i
      by_cases hi : i < K
      · simpa only [y, F, min_eq_left (Nat.succ_le_of_lt hi), min_eq_left hi.le,
          if_pos hi, sub_zero]
          using hgap i hi
      · simpa only [F, if_neg hi, mul_zero, sub_zero] using
          (sq_nonneg (dist (y (i+1)) (y i)))
  have hd := orbit.displacement hk hk' le_rfl K
  have hden : 0 < 1 - Real.sqrt (1 - κ) :=
    sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
  have hu := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hF 0 (Nat.zero_le _))) hden.le
  simp only [y, min_self, min_eq_left (Nat.zero_le K), zero_div, Real.sqrt_zero,
    mul_zero, add_zero] at hd
  exact hd.trans hu

/-- For the initial indicator, B = 4q E(0). A boundary below q/(16 C²)
times the starting mass guarantees squared movement below one sixty-fourth
of that mass, where C is the reciprocal spectral denominator. -/
theorem indicator_displacement {d E q C M : ℝ} (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hq : 0 < q) (hC : 0 < C) (hmove : d ≤ C * Real.sqrt E)
    (hcut : 4 * q * E < q / (16 * C ^ 2) * M) : 64 * d ^ 2 < M := by
  have hs := (sq_le_sq₀ hd (mul_nonneg hC.le (Real.sqrt_nonneg _))).mpr hmove
  rw [mul_pow, Real.sq_sqrt hE] at hs
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hcut
  apply lt_of_mul_lt_mul_left _ hq.le
  linarith only [hcut, mul_le_mul_of_nonneg_left hs hq.le]

/-- Combine the local estimates in the form needed by the finite level-set
argument. The path metric, initial boundary and terminal edge energy use
counting measure. The upper bound is relative to T, even for very small T. -/
theorem level_bounds {A : Type*} [Fintype A] [DecidableEq A]
    (w : A → A → ℝ) (hw : ∀ i j, 0 ≤ w i j) (g : A → ℝ) (T : Finset A)
    (x : ℕ → X) (E : ℕ → ℝ) (K : ℕ) {κ q : ℝ}
    (hk : 0 < κ) (hk' : κ ≤ 1) (hq : 0 < q)
    (hrow : ∀ i, ∑ j, w i j = q) (hcol : ∀ j, ∑ i, w i j = q)
    (hn : ∀ i ≤ K, 0 ≤ E i)
    (hloss : ∀ i < K, E (i + 1) + dist (x (i + 1)) (x i) ^ 2 ≤ E i)
    (hgap : ∀ i < K, κ * E i ≤ dist (x (i + 1)) (x i) ^ 2)
    (he0 : E 0 ≤ T.card) (hg : ∑ i, g i ^ 2 ≤ (T.card : ℝ))
    (hcut : 4 * q * E 0 < q / (16 * ((1 - Real.sqrt (1 - κ))⁻¹) ^ 2) * T.card)
    (hchange : (∑ i, (g i - (if i ∈ T then 1 else 0)) ^ 2) = dist (x K) (x 0) ^ 2)
    (hgrad : ∑ i, ∑ j, w i j * (g i - g j) ^ 2 ≤ 4 * q * E K) :
    64 * (∑ i, (g i - (if i ∈ T then 1 else 0)) ^ 2) ≤ (T.card : ℝ) ∧
    4 * (∑ i, ∑ j, w i j * |g i ^ 2 - g j ^ 2|) ≤
      (16 * q * Real.sqrt (1 - κ) ^ K) * T.card := by
  obtain ⟨decay, move⟩ := local_smoothing x E K hk hk' hn hloss hgap
  constructor
  · have hden : 0 < 1 - Real.sqrt (1 - κ) :=
      sub_pos.mpr ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
    rw [div_eq_mul_inv, mul_comm] at move
    rw [hchange]
    exact (indicator_displacement dist_nonneg (hn 0 (Nat.zero_le _)) hq
      (inv_pos.mpr hden) move hcut).le
  · have henergy : E K ≤ Real.sqrt (1 - κ) ^ (2 * K) * (T.card : ℝ) := by
      rw [pow_mul, Real.sq_sqrt (sub_nonneg.mpr hk')]
      exact decay.trans (mul_le_mul_of_nonneg_left he0 (pow_nonneg (sub_nonneg.mpr hk') _))
    have hgrad' := hgrad.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
    rw [← mul_assoc] at hgrad'
    have h := cut_energy w hw g T K hq.le (Real.sqrt_nonneg _) hrow hcol hg hgrad'
    linarith only [h]

end Local


end Sec7.CutEnergy
