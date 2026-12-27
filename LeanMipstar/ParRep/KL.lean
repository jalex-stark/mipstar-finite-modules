import LeanMipstar.ParRep.Prob

/-!
# Kullback–Leibler divergence on finite types, and Pinsker's inequality

Classical information theory used in BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), Section 3.3
(lines 680–808), through Holenstein's Lemma 4.1 and Corollary 4.3 (see `Holenstein.lean`).

Distributions are functions `Ω → ℝ` on a `Fintype`, with nonnegativity and normalisation as
explicit hypotheses (as in `Prob.lean`).

* `klDiv P Q = ∑ₓ P x log (P x / Q x)`, with the **natural** logarithm. It is only meaningful
  under absolute continuity `AbsCont P Q` (`Q x = 0 → P x = 0`); without it, Lean's conventions
  `t / 0 = 0`, `log 0 = 0` silently drop the infinite terms.
* `klDiv_nonneg` (Gibbs), `tvDist_sq_le_klDiv` and `tvDist_le_sqrt_klDiv` (Pinsker:
  `‖P - Q‖ ≤ √(D(P‖Q)/2)`, with `‖·‖` the total variation distance `tvDist` of `Prob.lean`).
* `sum_klDiv_marginal_le`: superadditivity of `D(Q ‖ ∏ᵢ Pᵢ)` over the marginals of `Q`.

The paper's logarithm is base 2 (line 908 defines `D_∞` through `2^λ`); every bound proved here in
natural log implies the corresponding base-2 bound, since `log y ≤ log₂ y` for `y ≥ 1`.

We use a self-contained finite definition rather than mathlib's measure-theoretic
`InformationTheory.klDiv` (which is `ℝ≥0∞`-valued and needs measures and Radon–Nikodym
derivatives): every proof below is a finite sum manipulation.

Pinsker is proved through the pointwise inequality (`sq_sub_le_mul_klTerm`)
`(a - b)² ≤ (2a/3 + 4b/3)(a log (a/b) - a + b)` and Cauchy–Schwarz.
-/

open Real

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace KL

/-- `g(t) = (2t + 4)(t log t - t + 1) - 3(t - 1)²`, the one-variable function behind Pinsker. -/
noncomputable def g0 (t : ℝ) : ℝ := (2 * t + 4) * (t * log t - t + 1) - 3 * (t - 1) ^ 2

/-- The derivative of `g0`. -/
noncomputable def g1 (t : ℝ) : ℝ :=
  2 * (t * log t - t + 1) + (2 * t + 4) * log t - 6 * (t - 1)

theorem hasDerivAt_g0 {t : ℝ} (ht : 0 < t) : HasDerivAt g0 (g1 t) t := by
  have hl : HasDerivAt log t⁻¹ t := hasDerivAt_log ht.ne'
  have h := (((hasDerivAt_id t).const_mul 2).add_const 4).mul
    ((((hasDerivAt_id t).mul hl).sub (hasDerivAt_id t)).add_const 1)
  have h2 := (((hasDerivAt_id t).sub_const 1).pow 2).const_mul 3
  convert h.sub h2 using 1
  simp only [g1, id, Pi.mul_apply, Pi.sub_apply]; field_simp; ring

theorem hasDerivAt_g1 {t : ℝ} (ht : 0 < t) : HasDerivAt g1 (4 * log t + 4 / t - 4) t := by
  have hl : HasDerivAt log t⁻¹ t := hasDerivAt_log ht.ne'
  have h := ((((hasDerivAt_id t).mul hl).sub (hasDerivAt_id t)).add_const 1).const_mul 2
  have h3 := (((hasDerivAt_id t).const_mul 2).add_const 4).mul hl
  have h4 := ((hasDerivAt_id t).sub_const 1).const_mul 6
  convert (h.add h3).sub h4 using 1
  simp only [id]; field_simp; ring

theorem g1_mono : MonotoneOn g1 (Set.Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
  · intro t ht; exact (hasDerivAt_g1 ht).continuousAt.continuousWithinAt
  · intro t ht; rw [interior_Ioi] at ht; exact (hasDerivAt_g1 ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have := one_sub_inv_le_log_of_pos ht
    rw [div_eq_mul_inv]; nlinarith

theorem g1_one : g1 1 = 0 := by simp [g1]

theorem g0_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ g0 t := by
  have hg0 : g0 1 = 0 := by simp [g0]
  rcases le_total t 1 with h | h
  · have : AntitoneOn g0 (Set.Ioc 0 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
      · intro s hs; exact (hasDerivAt_g0 hs.1).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Ioc] at hs; exact (hasDerivAt_g0 hs.1).hasDerivWithinAt
      · intro s hs; rw [interior_Ioc] at hs
        rw [← g1_one]; exact g1_mono hs.1 (Set.mem_Ioi.2 one_pos) hs.2.le
    have := this ⟨ht, h⟩ ⟨one_pos, le_rfl⟩ h
    linarith
  · have : MonotoneOn g0 (Set.Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      · intro s hs
        exact (hasDerivAt_g0 (lt_of_lt_of_le one_pos hs)).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Ici] at hs
        exact (hasDerivAt_g0 (lt_trans one_pos hs)).hasDerivWithinAt
      · intro s hs; rw [interior_Ici] at hs
        rw [← g1_one]
        exact g1_mono (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (lt_trans one_pos hs)) hs.le
    have := this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
    linarith

end KL

/-- The KL summand `a log (a/b) - a + b`, which is pointwise nonnegative. -/
noncomputable def klTerm (a b : ℝ) : ℝ := a * log (a / b) - a + b

theorem klTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    0 ≤ klTerm a b := by
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0; simp [klTerm, hab rfl]
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0; simpa [klTerm] using hb
  have h := one_sub_inv_le_log_of_pos (div_pos ha0 hb0)
  rw [inv_div] at h
  have h2 : a * (1 - b / a) = a - b := by field_simp
  unfold klTerm
  nlinarith [mul_le_mul_of_nonneg_left h ha0.le]

/-- The pointwise inequality behind Pinsker: `(a - b)² ≤ (2a/3 + 4b/3)(a log (a/b) - a + b)`. -/
theorem sq_sub_le_mul_klTerm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    (a - b) ^ 2 ≤ (2 * a / 3 + 4 * b / 3) * klTerm a b := by
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0; simp [klTerm, hab rfl]
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0; simp [klTerm]; nlinarith
  set t := a / b with ht
  have hat : a = t * b := by rw [ht]; field_simp
  have htp : 0 < t := div_pos ha0 hb0
  have key := KL.g0_nonneg htp
  have heq : (2 * a / 3 + 4 * b / 3) * klTerm a b - (a - b) ^ 2 = b ^ 2 * KL.g0 t / 3 := by
    rw [klTerm, ← ht, hat]; simp only [KL.g0]; ring
  have : 0 ≤ b ^ 2 * KL.g0 t / 3 := by positivity
  linarith

variable {Ω : Type*} [Fintype Ω]

/-- The Kullback–Leibler divergence `D(P ‖ Q) = ∑ₓ P x log (P x / Q x)` (natural logarithm;
BVY line 936 for distributions). Meaningful under `AbsCont P Q`. -/
noncomputable def klDiv (P Q : Ω → ℝ) : ℝ := ∑ x, P x * log (P x / Q x)

/-- Absolute continuity `P ≪ Q`: `Q x = 0 → P x = 0`. -/
def AbsCont (P Q : Ω → ℝ) : Prop := ∀ x, Q x = 0 → P x = 0

theorem sum_klTerm (P Q : Ω → ℝ) (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) :
    ∑ x, klTerm (P x) (Q x) = klDiv P Q := by
  simp only [klTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP1, hQ1, klDiv]; ring

/-- Gibbs' inequality: `D(P ‖ Q) ≥ 0`. -/
theorem klDiv_nonneg {P Q : Ω → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) (hac : AbsCont P Q) : 0 ≤ klDiv P Q := by
  rw [← sum_klTerm P Q hP1 hQ1]
  exact Finset.sum_nonneg fun x _ => klTerm_nonneg (hP0 x) (hQ0 x) (hac x)

/-- Jensen for the square root: `∑ wᵢ √aᵢ ≤ √(∑ wᵢ aᵢ)` when `∑ wᵢ ≤ 1`. -/
theorem sum_mul_sqrt_le_sqrt_wsum {ι : Type*} (s : Finset ι) {w a : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) (hw1 : ∑ i ∈ s, w i ≤ 1) :
    ∑ i ∈ s, w i * √(a i) ≤ √(∑ i ∈ s, w i * a i) := by
  have h1 : ∀ i, w i * √(a i) = √(w i) * √(w i * a i) := by
    intro i
    rw [Real.sqrt_mul (hw i), ← mul_assoc, Real.mul_self_sqrt (hw i)]
  simp only [h1]
  refine (Real.sum_sqrt_mul_sqrt_le s hw fun i => mul_nonneg (hw i) (ha i)).trans ?_
  have : √(∑ i ∈ s, w i) ≤ 1 := Real.sqrt_le_one.mpr hw1
  have h0 : 0 ≤ √(∑ i ∈ s, w i * a i) := Real.sqrt_nonneg _
  nlinarith

/-- **Pinsker's inequality**, squared form: `‖P - Q‖² ≤ D(P ‖ Q) / 2` (natural logarithm). -/
theorem tvDist_sq_le_klDiv {P Q : Ω → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) (hac : AbsCont P Q) :
    tvDist P Q ^ 2 ≤ klDiv P Q / 2 := by
  set w : Ω → ℝ := fun x => 2 * P x / 3 + 4 * Q x / 3
  set k : Ω → ℝ := fun x => klTerm (P x) (Q x)
  have hw0 : ∀ x, 0 ≤ w x := fun x => by have := hP0 x; have := hQ0 x; positivity
  have hk0 : ∀ x, 0 ≤ k x := fun x => klTerm_nonneg (hP0 x) (hQ0 x) (hac x)
  have hw1 : ∑ x, w x = 2 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hP1, hQ1]; norm_num
  have hk1 : ∑ x, k x = klDiv P Q := sum_klTerm P Q hP1 hQ1
  have hpt : ∀ x, |P x - Q x| ≤ √(w x) * √(k x) := by
    intro x
    rw [← Real.sqrt_mul (hw0 x), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_sub_le_mul_klTerm (hP0 x) (hQ0 x) (hac x))
  have hS : ∑ x, |P x - Q x| ≤ √2 * √(klDiv P Q) := by
    calc ∑ x, |P x - Q x| ≤ ∑ x, √(w x) * √(k x) := Finset.sum_le_sum fun x _ => hpt x
      _ ≤ √(∑ x, w x) * √(∑ x, k x) := Real.sum_sqrt_mul_sqrt_le _ hw0 hk0
      _ = √2 * √(klDiv P Q) := by rw [hw1, hk1]
  have hS0 : 0 ≤ ∑ x, |P x - Q x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : 0 ≤ klDiv P Q := hk1 ▸ Finset.sum_nonneg fun x _ => hk0 x
  have hsq : (∑ x, |P x - Q x|) ^ 2 ≤ 2 * klDiv P Q := by
    calc (∑ x, |P x - Q x|) ^ 2 ≤ (√2 * √(klDiv P Q)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
      _ = 2 * klDiv P Q := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hD]
  unfold tvDist
  nlinarith

/-- **Pinsker's inequality** `‖P - Q‖ ≤ √(D(P ‖ Q) / 2)` (natural logarithm). -/
theorem tvDist_le_sqrt_klDiv {P Q : Ω → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) (hac : AbsCont P Q) :
    tvDist P Q ≤ √(klDiv P Q / 2) := by
  rw [← Real.sqrt_sq (tvDist_nonneg P Q)]
  exact Real.sqrt_le_sqrt (tvDist_sq_le_klDiv hP0 hQ0 hP1 hQ1 hac)

/-- A ratio bound: if `P x ≤ c · Q x` wherever `P x ≠ 0`, then `D(P ‖ Q) ≤ log c`. -/
theorem klDiv_le_log_of_le {P Q : Ω → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hQ0 : ∀ x, 0 ≤ Q x) {c : ℝ} (hle : ∀ x, P x ≠ 0 → P x ≤ c * Q x) :
    klDiv P Q ≤ log c := by
  have hterm : ∀ x, P x * log (P x / Q x) ≤ P x * log c := by
    intro x
    by_cases hx : P x = 0
    · simp [hx]
    have hPp : 0 < P x := lt_of_le_of_ne (hP0 x) (Ne.symm hx)
    have hQp : 0 < Q x := by
      rcases (hQ0 x).eq_or_lt with h | h
      · have := hle x hx; rw [← h, mul_zero] at this; linarith
      · exact h
    apply mul_le_mul_of_nonneg_left _ hPp.le
    exact Real.log_le_log (div_pos hPp hQp) ((div_le_iff₀ hQp).2 (hle x hx))
  calc klDiv P Q ≤ ∑ x, P x * log c := Finset.sum_le_sum fun x _ => hterm x
    _ = log c := by rw [← Finset.sum_mul, hP1, one_mul]

/-- Gibbs' inequality in the form `∑ P log (S / P) ≤ ∑ S - ∑ P` for any nonnegative `S` with
`P ≪ S` (from `log y ≤ y - 1`). -/
theorem sum_mul_log_div_le {P S : Ω → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hS0 : ∀ x, 0 ≤ S x)
    (hac : AbsCont P S) : ∑ x, P x * log (S x / P x) ≤ ∑ x, S x - ∑ x, P x := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hP0 x).eq_or_lt with h | h
  · rw [← h]; simp [hS0 x]
  have hS : 0 < S x := lt_of_le_of_ne (hS0 x) fun h' => h.ne' (hac x h'.symm)
  have := Real.log_le_sub_one_of_pos (div_pos hS h)
  have h2 : P x * (S x / P x - 1) = S x - P x := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left this h.le]

/-! ### Superadditivity over a product reference measure -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  [∀ i, DecidableEq (U i)]

/-- The marginal `Q_{Uᵢ}` of a distribution `Q` on `∏ᵢ Uᵢ`. -/
noncomputable def marginal (Q : (∀ i, U i) → ℝ) (i : ι) (v : U i) : ℝ :=
  ∑ u with u i = v, Q u

/-- The product distribution `∏ᵢ Pᵢ`. -/
noncomputable def prodDist (P : ∀ i, U i → ℝ) (u : ∀ i, U i) : ℝ := ∏ i, P i (u i)

theorem sum_mul_comp_eq_marginal (Q : (∀ i, U i) → ℝ) (i : ι) (f : U i → ℝ) :
    ∑ u, Q u * f (u i) = ∑ v, marginal Q i v * f v := by
  simp only [marginal, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (fun u => u i) (fun u => Q u * f (u i))]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u hu => ?_
  rw [(Finset.mem_filter.1 hu).2]

theorem sum_marginal (Q : (∀ i, U i) → ℝ) (i : ι) : ∑ v, marginal Q i v = ∑ u, Q u := by
  have := sum_mul_comp_eq_marginal Q i (fun _ => 1)
  simpa using this.symm

theorem marginal_nonneg {Q : (∀ i, U i) → ℝ} (hQ0 : ∀ u, 0 ≤ Q u) (i : ι) (v : U i) :
    0 ≤ marginal Q i v := Finset.sum_nonneg fun u _ => hQ0 u

theorem le_marginal {Q : (∀ i, U i) → ℝ} (hQ0 : ∀ u, 0 ≤ Q u) (u : ∀ i, U i) (i : ι) :
    Q u ≤ marginal Q i (u i) :=
  Finset.single_le_sum (fun w _ => hQ0 w) (Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩)

theorem sum_prodDist {P : ∀ i, U i → ℝ} (hP1 : ∀ i, ∑ v, P i v = 1) :
    ∑ u, prodDist P u = 1 := by
  simp only [prodDist]
  rw [← Fintype.prod_sum (fun i v => P i v)]
  simp [hP1]

theorem prodDist_nonneg {P : ∀ i, U i → ℝ} (hP0 : ∀ i v, 0 ≤ P i v) (u : ∀ i, U i) :
    0 ≤ prodDist P u := Finset.prod_nonneg fun i _ => hP0 i (u i)

/-- Expansion of `D(Q ‖ ∏ Pᵢ)` as `∑ Q log Q - ∑ᵢ ∑ᵥ Qᵢ(v) log Pᵢ(v)`. -/
theorem klDiv_prodDist_eq (Q : (∀ i, U i) → ℝ) (P : ∀ i, U i → ℝ)
    (hac : ∀ u, Q u ≠ 0 → ∀ i, P i (u i) ≠ 0) :
    klDiv Q (prodDist P) =
      ∑ u, Q u * log (Q u) - ∑ i, ∑ v, marginal Q i v * log (P i v) := by
  have hterm : ∀ u, Q u * log (Q u / prodDist P u) =
      Q u * log (Q u) - ∑ i, Q u * log (P i (u i)) := by
    intro u
    by_cases hu : Q u = 0
    · simp [hu]
    have hp : prodDist P u ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hac u hu i
    rw [Real.log_div hu hp, prodDist, Real.log_prod (fun i _ => hac u hu i), mul_sub,
      Finset.mul_sum]
  simp only [klDiv, hterm, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => sum_mul_comp_eq_marginal Q i (fun v => log (P i v))

/-- Expansion of `D(Qᵢ ‖ Pᵢ)`. -/
theorem klDiv_marginal_eq (Q : (∀ i, U i) → ℝ) (P : ∀ i, U i → ℝ)
    (hac : ∀ u, Q u ≠ 0 → ∀ i, P i (u i) ≠ 0) (i : ι) :
    klDiv (marginal Q i) (P i) =
      ∑ v, marginal Q i v * log (marginal Q i v) - ∑ v, marginal Q i v * log (P i v) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : marginal Q i v = 0
  · simp [hv]
  obtain ⟨u, hu, hQu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hPv : P i v ≠ 0 := (Finset.mem_filter.1 hu).2 ▸ hac u hQu i
  rw [Real.log_div hv hPv, mul_sub]

/-- **Superadditivity**: for `Q` on `∏ᵢ Uᵢ` and a product reference `∏ᵢ Pᵢ`,
`∑ᵢ D(Qᵢ ‖ Pᵢ) ≤ D(Q ‖ ∏ᵢ Pᵢ)` (the chain rule plus `D(Q ‖ ∏ Qᵢ) ≥ 0`). -/
theorem sum_klDiv_marginal_le {Q : (∀ i, U i) → ℝ} (hQ0 : ∀ u, 0 ≤ Q u) (hQ1 : ∑ u, Q u = 1)
    (P : ∀ i, U i → ℝ) (hac : ∀ u, Q u ≠ 0 → ∀ i, P i (u i) ≠ 0) :
    ∑ i, klDiv (marginal Q i) (P i) ≤ klDiv Q (prodDist P) := by
  have hacM : ∀ u, Q u ≠ 0 → ∀ i, marginal Q i (u i) ≠ 0 := fun u hu i =>
    (lt_of_lt_of_le (lt_of_le_of_ne (hQ0 u) (Ne.symm hu)) (le_marginal hQ0 u i)).ne'
  have hself : 0 ≤ klDiv Q (prodDist (marginal Q)) := by
    refine klDiv_nonneg hQ0 (prodDist_nonneg fun i v => marginal_nonneg hQ0 i v) hQ1
      (sum_prodDist fun i => (sum_marginal Q i).trans hQ1) fun u hu => ?_
    by_contra h
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hacM u h i) hu
  rw [klDiv_prodDist_eq Q _ hacM] at hself
  rw [klDiv_prodDist_eq Q P hac]
  simp only [klDiv_marginal_eq Q P hac, Finset.sum_sub_distrib]
  linarith

end Product

end MIPStar
