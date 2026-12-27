import LeanMipstar.QInfo.EntropySSA
import LeanMipstar.QInfo.Helstrom

/-!
# Quantum Pinsker inequality (BVY `prop:pinsker`, line 920)

`‖ρ - σ‖₁² / (2 ln 2) ≤ D(ρ‖σ)` (relative entropy in base 2).

Route: let `Q` be the Helstrom projection of `ρ - σ` (`exists_projection_traceNorm_eq`), so that
`‖ρ - σ‖₁ = 2 (Tr Qρ - Tr Qσ)`. The two-outcome measurement `{Q, 1 - Q}` is an isometry
`V : ℂⁿ → ℂ² ⊗ ℂⁿ` (`measIso`) followed by the partial trace over `ℂⁿ`; relative entropy is
invariant under `V` (`relEnt_conj_isometry`) and monotone under the partial trace, and the
resulting diagonal states have relative entropy equal to the classical one (`relEnt_cqState`).
The classical Pinsker inequality (`klDiv_ge_pinsker`) finishes the proof; it is proved here through
the pointwise inequality `(a - b)² ≤ (2a/3 + 4b/3)(a ln(a/b) - a + b)`, following the same route
as `ParRep/KL.lean` (which this library does not import).

* `relEnt_ge_pinsker_of`: from the hypothesis `RelEntropyMonotone`.
* `relEnt_ge_pinsker`: unconditional.
-/

open Matrix Real
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

/-! ### Classical Pinsker -/

namespace Pinsker

/-- `g(t) = (2t + 4)(t ln t - t + 1) - 3(t - 1)²`. -/
noncomputable def pinG0 (t : ℝ) : ℝ := (2 * t + 4) * (t * log t - t + 1) - 3 * (t - 1) ^ 2

/-- The derivative of `pinG0`. -/
noncomputable def pinG1 (t : ℝ) : ℝ :=
  2 * (t * log t - t + 1) + (2 * t + 4) * log t - 6 * (t - 1)

theorem hasDerivAt_pinG0 {t : ℝ} (ht : 0 < t) : HasDerivAt pinG0 (pinG1 t) t := by
  have hl : HasDerivAt log t⁻¹ t := hasDerivAt_log ht.ne'
  have h := (((hasDerivAt_id t).const_mul 2).add_const 4).mul
    ((((hasDerivAt_id t).mul hl).sub (hasDerivAt_id t)).add_const 1)
  have h2 := (((hasDerivAt_id t).sub_const 1).pow 2).const_mul 3
  convert h.sub h2 using 1
  simp only [pinG1, id, Pi.mul_apply, Pi.sub_apply]; field_simp; ring

theorem hasDerivAt_pinG1 {t : ℝ} (ht : 0 < t) :
    HasDerivAt pinG1 (4 * log t + 4 / t - 4) t := by
  have hl : HasDerivAt log t⁻¹ t := hasDerivAt_log ht.ne'
  have h := ((((hasDerivAt_id t).mul hl).sub (hasDerivAt_id t)).add_const 1).const_mul 2
  have h3 := (((hasDerivAt_id t).const_mul 2).add_const 4).mul hl
  have h4 := ((hasDerivAt_id t).sub_const 1).const_mul 6
  convert (h.add h3).sub h4 using 1
  simp only [id]; field_simp; ring

theorem pinG1_mono : MonotoneOn pinG1 (Set.Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
  · intro t ht; exact (hasDerivAt_pinG1 ht).continuousAt.continuousWithinAt
  · intro t ht; rw [interior_Ioi] at ht; exact (hasDerivAt_pinG1 ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have := one_sub_inv_le_log_of_pos ht
    rw [div_eq_mul_inv]; nlinarith

theorem pinG1_one : pinG1 1 = 0 := by simp [pinG1]

theorem pinG0_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ pinG0 t := by
  have hg0 : pinG0 1 = 0 := by simp [pinG0]
  rcases le_total t 1 with h | h
  · have : AntitoneOn pinG0 (Set.Ioc 0 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
      · intro s hs; exact (hasDerivAt_pinG0 hs.1).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Ioc] at hs; exact (hasDerivAt_pinG0 hs.1).hasDerivWithinAt
      · intro s hs; rw [interior_Ioc] at hs
        rw [← pinG1_one]; exact pinG1_mono hs.1 (Set.mem_Ioi.2 one_pos) hs.2.le
    have := this ⟨ht, h⟩ ⟨one_pos, le_rfl⟩ h
    linarith
  · have : MonotoneOn pinG0 (Set.Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      · intro s hs
        exact (hasDerivAt_pinG0 (lt_of_lt_of_le one_pos hs)).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Ici] at hs
        exact (hasDerivAt_pinG0 (lt_trans one_pos hs)).hasDerivWithinAt
      · intro s hs; rw [interior_Ici] at hs
        rw [← pinG1_one]
        exact pinG1_mono (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (lt_trans one_pos hs)) hs.le
    have := this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
    linarith

/-- The summand `a ln (a/b) - a + b`. -/
noncomputable def pinTerm (a b : ℝ) : ℝ := a * log (a / b) - a + b

theorem pinTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    0 ≤ pinTerm a b := by
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0; simp [pinTerm, hab rfl]
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0; simpa [pinTerm] using hb
  have h := one_sub_inv_le_log_of_pos (div_pos ha0 hb0)
  rw [inv_div] at h
  have h2 : a * (1 - b / a) = a - b := by field_simp
  unfold pinTerm
  nlinarith [mul_le_mul_of_nonneg_left h ha0.le]

theorem sq_sub_le_mul_pinTerm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    (a - b) ^ 2 ≤ (2 * a / 3 + 4 * b / 3) * pinTerm a b := by
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0; simp [pinTerm, hab rfl]
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0; simp [pinTerm]; nlinarith
  set t := a / b with ht
  have hat : a = t * b := by rw [ht]; field_simp
  have htp : 0 < t := div_pos ha0 hb0
  have key := pinG0_nonneg htp
  have heq : (2 * a / 3 + 4 * b / 3) * pinTerm a b - (a - b) ^ 2 = b ^ 2 * pinG0 t / 3 := by
    rw [pinTerm, ← ht, hat]; simp only [pinG0]; ring
  have : 0 ≤ b ^ 2 * pinG0 t / 3 := by positivity
  linarith

end Pinsker

open Pinsker in
/-- Classical Pinsker (natural logarithm): `(∑ₓ |P x - Q x|)² ≤ 2 ∑ₓ P x ln (P x / Q x)`. -/
theorem sum_abs_sub_sq_le {X : Type*} [Fintype X] {P Q : X → ℝ} (hP0 : ∀ x, 0 ≤ P x)
    (hQ0 : ∀ x, 0 ≤ Q x) (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1)
    (hac : ∀ x, Q x = 0 → P x = 0) :
    (∑ x, |P x - Q x|) ^ 2 ≤ 2 * ∑ x, P x * log (P x / Q x) := by
  set w : X → ℝ := fun x => 2 * P x / 3 + 4 * Q x / 3
  set k : X → ℝ := fun x => pinTerm (P x) (Q x)
  have hw0 : ∀ x, 0 ≤ w x := fun x => by have := hP0 x; have := hQ0 x; positivity
  have hk0 : ∀ x, 0 ≤ k x := fun x => pinTerm_nonneg (hP0 x) (hQ0 x) (hac x)
  have hw1 : ∑ x, w x = 2 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hP1, hQ1]
    norm_num
  have hk1 : ∑ x, k x = ∑ x, P x * log (P x / Q x) := by
    simp only [k, pinTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP1, hQ1]; ring
  have hpt : ∀ x, |P x - Q x| ≤ √(w x) * √(k x) := by
    intro x
    rw [← Real.sqrt_mul (hw0 x), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_sub_le_mul_pinTerm (hP0 x) (hQ0 x) (hac x))
  have hS : ∑ x, |P x - Q x| ≤ √2 * √(∑ x, k x) := by
    calc ∑ x, |P x - Q x| ≤ ∑ x, √(w x) * √(k x) := Finset.sum_le_sum fun x _ => hpt x
      _ ≤ √(∑ x, w x) * √(∑ x, k x) := Real.sum_sqrt_mul_sqrt_le _ hw0 hk0
      _ = √2 * √(∑ x, k x) := by rw [hw1]
  have hS0 : 0 ≤ ∑ x, |P x - Q x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : 0 ≤ ∑ x, k x := Finset.sum_nonneg fun x _ => hk0 x
  rw [← hk1]
  calc (∑ x, |P x - Q x|) ^ 2 ≤ (√2 * √(∑ x, k x)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    _ = 2 * ∑ x, k x := by rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hD]

/-- Classical Pinsker in base `2` and in `EReal`:
`(∑ₓ |P x - Q x|)² / (2 ln 2) ≤ D(P‖Q)`. -/
theorem klDiv_ge_pinsker {X : Type*} [Fintype X] [DecidableEq X] {P Q : X → ℝ}
    (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x) (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) :
    (((∑ x, |P x - Q x|) ^ 2 / (2 * log 2) : ℝ) : EReal) ≤ klDiv P Q := by
  unfold klDiv
  split_ifs with hac
  · refine EReal.coe_le_coe_iff.2 ?_
    have hl : 0 < log 2 := log_pos one_lt_two
    have h := sum_abs_sub_sq_le hP0 hQ0 hP1 hQ1 hac
    have : ∑ x, P x * logb entLogBase (P x / Q x) = (∑ x, P x * log (P x / Q x)) / log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [entLogBase, logb, mul_div_assoc]
    rw [this, div_le_div_iff₀ (by positivity) hl]
    nlinarith
  · exact le_top

/-! ### The two-outcome measurement as an isometry -/

section Measurement

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The two measurement operators `Q` (outcome `true`) and `1 - Q` (outcome `false`). -/
noncomputable def measOp (Q : Matrix n n ℂ) (b : Bool) : Matrix n n ℂ := if b then Q else 1 - Q

/-- The isometry `v ↦ |1⟩ ⊗ Qv + |0⟩ ⊗ (1 - Q)v` of the measurement `{Q, 1 - Q}` (the `Unit`
factor makes the outcome register a `cqState` register). -/
noncomputable def measIso (Q : Matrix n n ℂ) : Matrix ((Bool × Unit) × n) n ℂ :=
  Matrix.of fun p j => measOp Q p.1.1 p.2 j

variable {Q : Matrix n n ℂ}

lemma measOp_conjTranspose (hQ : Qᴴ = Q) (b : Bool) : (measOp Q b)ᴴ = measOp Q b := by
  cases b <;> simp [measOp, hQ, conjTranspose_sub]

lemma measOp_mul (hQQ : Q * Q = Q) (b c : Bool) :
    measOp Q b * measOp Q c = if b = c then measOp Q b else 0 := by
  cases b <;> cases c <;>
    simp [measOp, Matrix.sub_mul, Matrix.mul_sub, hQQ]

lemma measIso_conj_apply (hQ : Qᴴ = Q) (ρ : Matrix n n ℂ) (p q : (Bool × Unit) × n) :
    (measIso Q * ρ * (measIso Q)ᴴ) p q = (measOp Q p.1.1 * ρ * measOp Q q.1.1) p.2 q.2 := by
  have h := measOp_conjTranspose hQ q.1.1
  conv_rhs => rw [← h]
  simp only [mul_apply, conjTranspose_apply, measIso, of_apply]

lemma measIso_isometry (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) : (measIso Q)ᴴ * measIso Q = 1 := by
  have hsum : ∑ b, (measOp Q b)ᴴ * measOp Q b = 1 := by
    simp only [Fintype.sum_bool, measOp_conjTranspose hQ, measOp_mul hQQ, if_true]
    simp only [measOp, Bool.false_eq_true, if_true, if_false, add_sub_cancel]
  rw [← hsum]
  ext i j
  simp only [mul_apply, conjTranspose_apply, measIso, of_apply, sum_apply,
    Fintype.sum_prod_type, Fintype.sum_unique]

end Measurement

section Quantum

variable {n : Type} [Fintype n] [DecidableEq n]

/-- After the measurement isometry and the partial trace over `ℂⁿ`, a state `ρ` becomes the
diagonal (classical) state of the outcome distribution `b ↦ Re Tr(Q_b ρ)`. -/
lemma traceB_measIso {Q ρ : Matrix n n ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hpsd : ∀ b, (measOp Q b).PosSemidef) (hρ : ρ.PosSemidef) :
    traceB (measIso Q * ρ * (measIso Q)ᴴ) =
      cqState (fun b => (measOp Q b * ρ).trace.re) fun _ => (1 : Matrix Unit Unit ℂ) := by
  ext ⟨b, u⟩ ⟨c, v⟩
  rw [traceB_apply, cqState_apply]
  simp only [measIso_conj_apply hQ]
  have htr : ∑ k, (measOp Q b * ρ * measOp Q c) k k = (measOp Q c * measOp Q b * ρ).trace := by
    change Matrix.trace _ = _
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr, measOp_mul hQQ]
  by_cases h : c = b
  · subst h
    rw [if_pos rfl, if_pos rfl,
      ofReal_re_of_nonneg (PosSemidef.trace_mul_nonneg (hpsd c) hρ)]
    simp
  · rw [if_neg h, if_neg (Ne.symm h), Matrix.zero_mul, trace_zero]

lemma isDensity_conj_isometry {m : Type} [Fintype m] {V : Matrix m n ℂ}
    (hV : Vᴴ * V = 1) {τ : Matrix n n ℂ} (hτ : IsDensity τ) : IsDensity (V * τ * Vᴴ) := by
  refine ⟨hτ.1.mul_mul_conjTranspose_same V, ?_⟩
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one, hτ.2]

lemma measOp_trace_re_nonneg {Q τ : Matrix n n ℂ} (hQ : (measOp Q b).PosSemidef)
    (hτ : τ.PosSemidef) : 0 ≤ (measOp Q b * τ).trace.re :=
  (Complex.nonneg_iff.1 (PosSemidef.trace_mul_nonneg hQ hτ)).1

lemma measOp_trace_re_sum (Q : Matrix n n ℂ) {τ : Matrix n n ℂ} (hτ : IsDensity τ) :
    ∑ b, (measOp Q b * τ).trace.re = 1 := by
  simp only [Fintype.sum_bool, measOp, if_true, Bool.false_eq_true, if_false, Matrix.sub_mul,
    Matrix.one_mul, trace_sub, hτ.2, Complex.sub_re, Complex.one_re]
  ring

/-- Quantum Pinsker from monotonicity of relative entropy under the partial trace
(BVY `prop:pinsker`, line 920): `‖ρ - σ‖₁² / (2 ln 2) ≤ D(ρ‖σ)`. -/
theorem relEnt_ge_pinsker_of (hM : RelEntropyMonotone) {ρ σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ((traceNorm (ρ - σ) ^ 2 / (2 * log 2) : ℝ) : EReal) ≤ relEnt ρ σ := by
  obtain ⟨Q, hQ0, hQ1, hQQ, hQn⟩ :=
    exists_projection_traceNorm_eq (hρ.1.isHermitian.sub hσ.1.isHermitian)
  have hQh : Qᴴ = Q := hQ0.isHermitian.eq
  have hpsd : ∀ b, (measOp Q b).PosSemidef := fun b => by cases b <;> simpa [measOp]
  have hV := measIso_isometry hQh hQQ
  set P : Bool → ℝ := fun b => (measOp Q b * ρ).trace.re with hPdef
  set R : Bool → ℝ := fun b => (measOp Q b * σ).trace.re with hRdef
  have hP0 : ∀ b, 0 ≤ P b := fun b => measOp_trace_re_nonneg (hpsd b) hρ.1
  have hR0 : ∀ b, 0 ≤ R b := fun b => measOp_trace_re_nonneg (hpsd b) hσ.1
  have hP1 : ∑ b, P b = 1 := measOp_trace_re_sum Q hρ
  have hR1 : ∑ b, R b = 1 := measOp_trace_re_sum Q hσ
  have h1 : IsDensity (1 : Matrix Unit Unit ℂ) := ⟨PosSemidef.one, by simp⟩
  -- the measured relative entropy is the classical one
  have hmeas : klDiv P R ≤ relEnt ρ σ := by
    have hmono := hM (Bool × Unit) n _ _ (isDensity_conj_isometry hV hρ)
      (isDensity_conj_isometry hV hσ)
    rw [relEnt_conj_isometry hV hρ.1.isHermitian hσ.1.isHermitian,
      traceB_measIso hQh hQQ hpsd hρ.1, traceB_measIso hQh hQQ hpsd hσ.1,
      relEnt_cqState hP0 (fun _ => h1) (fun _ => h1)] at hmono
    simpa only [relEnt_self, mul_zero, Finset.sum_const_zero, add_zero] using hmono
  -- the trace distance is the total variation distance of the measured distributions
  have htn : traceNorm (ρ - σ) ^ 2 = (∑ b, |P b - R b|) ^ 2 := by
    have hPf : P false = 1 - P true := by
      rw [← hP1, Fintype.sum_bool]; ring
    have hRf : R false = 1 - R true := by
      rw [← hR1, Fintype.sum_bool]; ring
    have htr : (ρ - σ).trace.re = 0 := by simp [trace_sub, hρ.2, hσ.2]
    have hq : (Q * (ρ - σ)).trace.re = P true - R true := by
      simp [hPdef, hRdef, measOp, Matrix.mul_sub, trace_sub]
    rw [← hQn, htr, hq, Fintype.sum_bool, hPf, hRf]
    have : |1 - P true - (1 - R true)| = |P true - R true| := by
      rw [show 1 - P true - (1 - R true) = -(P true - R true) by ring, abs_neg]
    rw [this, ← two_mul, mul_pow, sq_abs]; ring
  rw [htn]
  exact (klDiv_ge_pinsker hP0 hR0 hP1 hR1).trans hmeas

/-- Quantum Pinsker inequality (BVY `prop:pinsker`, line 920), unconditional:
`‖ρ - σ‖₁² / (2 ln 2) ≤ D(ρ‖σ)` for density matrices, with `D` in base `2`. -/
theorem relEnt_ge_pinsker {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ((traceNorm (ρ - σ) ^ 2 / (2 * log 2) : ℝ) : EReal) ≤ relEnt ρ σ :=
  relEnt_ge_pinsker_of relEntropyMonotone hρ hσ

end Quantum

end MIPStar.QInfo
