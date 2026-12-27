import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Game.Basic
import LeanMipstar.Semidecide.Cert
import LeanMipstar.Semidecide.Check
import LeanMipstar.Semidecide.Witness

/-!
# Completeness of certificates

* `RealGood.scale`: the real conditions are invariant under rescaling.
* `eventually_realGood`: strict conditions at a limit point hold along a convergent sequence.
* `exists_realGood`: below the entangled value, Gaussian-integer data satisfying the real
  conditions exist (round a slightly shrunk optimal-ish strategy at a fine scale).
* `gt_iff_exists_witness`: `a / (b + 1) < ω*(C)` iff some witness list is accepted by `check`.
-/

open scoped Kronecker ComplexOrder Topology
open Matrix Filter

set_option linter.deprecated false

namespace MIPStar
namespace Semidecide

section Scale

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

omit [DecidableEq ιA] [DecidableEq ιB] in
lemma certNum_smul (G : Game X Y A B) (P : X → A → Matrix ιA ιA ℂ)
    (Q : Y → B → Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) (r r' t : ℝ) :
    certNum G (fun x a => (r : ℂ) • P x a) (fun y b => (r' : ℂ) • Q y b) ((t : ℂ) • v) =
      r * r' * t ^ 2 * certNum G P Q v := by
  simp only [certNum, pairVal_smul_left, pairVal_smul_right, pairVal_smul_vec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma conjTranspose_smul_mul_self {n : Type*} [Fintype n] (t : ℝ) (K : Matrix n n ℂ) :
    ((t : ℂ) • K)ᴴ * ((t : ℂ) • K) = ((t ^ 2 : ℝ) : ℂ) • (Kᴴ * K) := by
  rw [conjTranspose_smul, smul_mul_smul_comm]
  simp [pow_two]

lemma dom_scale {Z : Type*} [Fintype Z] {d : ℕ} (M : Z → Matrix (Fin d) (Fin d) ℂ) {T t : ℝ}
    (ht2 : 0 < t ^ 2)
    (hM : ∀ i, ∑ j, (if i = j then 0 else |((∑ a, (M a)ᴴ * M a) i j).re| +
        |((∑ a, (M a)ᴴ * M a) i j).im|) ≤ T - ((∑ a, (M a)ᴴ * M a) i i).re) (i : Fin d) :
    ∑ j, (if i = j then 0 else |((∑ a, ((t : ℂ) • M a)ᴴ * ((t : ℂ) • M a)) i j).re| +
        |((∑ a, ((t : ℂ) • M a)ᴴ * ((t : ℂ) • M a)) i j).im|) ≤
        t ^ 2 * T - ((∑ a, ((t : ℂ) • M a)ᴴ * ((t : ℂ) • M a)) i i).re := by
  simp only [conjTranspose_smul_mul_self, ← Finset.smul_sum, smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos ht2]
  have := mul_le_mul_of_nonneg_left (hM i) ht2.le
  rw [Finset.mul_sum] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (this.trans (le_of_eq ?_))
  · split_ifs <;> ring
  · ring

/-- Real conditions are invariant under rescaling the data by `t` and the bound by `t ^ 2`. -/
lemma RealGood.scale {G : Game X Y A B} {c T : ℝ} {dA dB : ℕ}
    {K : X → A → Matrix (Fin dA) (Fin dA) ℂ} {L : Y → B → Matrix (Fin dB) (Fin dB) ℂ}
    {v : Fin dA × Fin dB → ℂ} (h : RealGood G c T K L v) {t : ℝ} (ht : 0 < t) :
    RealGood G c (t ^ 2 * T) (fun x a => (t : ℂ) • K x a) (fun y b => (t : ℂ) • L y b)
      ((t : ℂ) • v) := by
  obtain ⟨hT, hv, htot, hA, hB, hc⟩ := h
  have ht2 : 0 < t ^ 2 := by positivity
  have hvv : (star ((t : ℂ) • v) ⬝ᵥ ((t : ℂ) • v)).re = t ^ 2 * (star v ⬝ᵥ v).re := by
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, pow_two]
  refine ⟨by positivity, by rw [hvv]; positivity, htot, fun x => dom_scale _ ht2 (hA x),
    fun y => dom_scale _ ht2 (hB y), ?_⟩
  simp only [conjTranspose_smul_mul_self]
  rw [certNum_smul, hvv]
  convert hc using 1
  rw [show t ^ 2 * T * (t ^ 2 * T) * (t ^ 2 * (star v ⬝ᵥ v).re) * G.total =
      (t ^ 2 * t ^ 2 * t ^ 2) * (T * T * (star v ⬝ᵥ v).re * G.total) by ring]
  exact mul_div_mul_left _ _ (by positivity)

end Scale

section Limit

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] {dA dB : ℕ}

lemma continuous_pairVal {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] :
    Continuous fun q : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ × (ιA × ιB → ℂ) =>
      pairVal q.1 q.2.1 q.2.2 := by
  have hk : Continuous fun q : Matrix ιA ιA ℂ × Matrix ιB ιB ℂ × (ιA × ιB → ℂ) =>
      q.1 ⊗ₖ q.2.1 := by
    refine continuous_matrix fun i j => ?_
    simp only [kroneckerMap_apply]
    fun_prop
  unfold pairVal
  fun_prop

/-- The data space. -/
abbrev Data (X Y A B : Type*) (dA dB : ℕ) :=
  (X → A → Matrix (Fin dA) (Fin dA) ℂ) × (Y → B → Matrix (Fin dB) (Fin dB) ℂ) ×
    (Fin dA × Fin dB → ℂ)

lemma continuous_certNum (G : Game X Y A B) :
    Continuous fun q : Data X Y A B dA dB =>
      certNum G (fun x a => (q.1 x a)ᴴ * q.1 x a) (fun y b => (q.2.1 y b)ᴴ * q.2.1 y b) q.2.2 := by
  unfold certNum
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ =>
    continuous_const.mul (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_)
  refine continuous_if_const _ (fun _ => ?_) fun _ => continuous_const
  exact continuous_pairVal.comp (f := fun q : Data X Y A B dA dB =>
    ((q.1 x a)ᴴ * q.1 x a, (q.2.1 y b)ᴴ * q.2.1 y b, q.2.2)) (by fun_prop)

lemma continuous_dom {Z : Type*} [Fintype Z] {d : ℕ} {D : Type*} [TopologicalSpace D]
    (M : D → Z → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ z, Continuous fun q => M q z) (i : Fin d) :
    Continuous fun q => ∑ j, (if i = j then 0 else |((∑ a, (M q a)ᴴ * M q a) i j).re| +
        |((∑ a, (M q a)ᴴ * M q a) i j).im|) := by
  refine continuous_finset_sum _ fun j _ => continuous_if_const _ (fun _ => continuous_const)
    fun _ => ?_
  fun_prop

lemma continuous_diag {Z : Type*} [Fintype Z] {d : ℕ} {D : Type*} [TopologicalSpace D]
    (M : D → Z → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ z, Continuous fun q => M q z) (i : Fin d) :
    Continuous fun q => ((∑ a, (M q a)ᴴ * M q a) i i).re := by
  fun_prop

/-- Strict conditions at a limit point hold eventually along a convergent sequence. -/
lemma eventually_realGood (G : Game X Y A B) (c : ℝ) {p : ℕ → Data X Y A B dA dB}
    {p0 : Data X Y A B dA dB} (hp : Tendsto p atTop (𝓝 p0))
    (hv : 0 < (star p0.2.2 ⬝ᵥ p0.2.2).re) (htot : 0 < G.total)
    (hA : ∀ x i, ∑ j, (if i = j then 0 else |((∑ a, (p0.1 x a)ᴴ * p0.1 x a) i j).re| +
        |((∑ a, (p0.1 x a)ᴴ * p0.1 x a) i j).im|) < 1 - ((∑ a, (p0.1 x a)ᴴ * p0.1 x a) i i).re)
    (hB : ∀ y i, ∑ j, (if i = j then 0 else |((∑ b, (p0.2.1 y b)ᴴ * p0.2.1 y b) i j).re| +
        |((∑ b, (p0.2.1 y b)ᴴ * p0.2.1 y b) i j).im|) <
        1 - ((∑ b, (p0.2.1 y b)ᴴ * p0.2.1 y b) i i).re)
    (hc : c * (star p0.2.2 ⬝ᵥ p0.2.2).re * G.total < certNum G
        (fun x a => (p0.1 x a)ᴴ * p0.1 x a) (fun y b => (p0.2.1 y b)ᴴ * p0.2.1 y b) p0.2.2) :
    ∀ᶠ m in atTop, RealGood G c 1 (p m).1 (p m).2.1 (p m).2.2 := by
  have ev : ∀ {f g : Data X Y A B dA dB → ℝ}, Continuous f → Continuous g → f p0 < g p0 →
      ∀ᶠ m in atTop, f (p m) < g (p m) := fun hf hg h =>
    ((hf.tendsto p0).comp hp).eventually_lt ((hg.tendsto p0).comp hp) h
  have hvc : Continuous fun q : Data X Y A B dA dB => (star q.2.2 ⬝ᵥ q.2.2).re := by fun_prop
  have e1 := ev continuous_const hvc hv
  have e2 := ev (f := fun q : Data X Y A B dA dB => c * (star q.2.2 ⬝ᵥ q.2.2).re * G.total)
    (by fun_prop) (continuous_certNum G) hc
  have e3 : ∀ᶠ m in atTop, ∀ x i, ∑ j, (if i = j then 0 else
      |((∑ a, ((p m).1 x a)ᴴ * (p m).1 x a) i j).re| +
      |((∑ a, ((p m).1 x a)ᴴ * (p m).1 x a) i j).im|) <
      1 - ((∑ a, ((p m).1 x a)ᴴ * (p m).1 x a) i i).re :=
    eventually_all.2 fun x => eventually_all.2 fun i =>
      ev (continuous_dom (fun q : Data X Y A B dA dB => q.1 x) (fun _ => by fun_prop) i)
        (continuous_const.sub (continuous_diag (fun q : Data X Y A B dA dB => q.1 x)
          (fun _ => by fun_prop) i)) (hA x i)
  have e4 : ∀ᶠ m in atTop, ∀ y i, ∑ j, (if i = j then 0 else
      |((∑ b, ((p m).2.1 y b)ᴴ * (p m).2.1 y b) i j).re| +
      |((∑ b, ((p m).2.1 y b)ᴴ * (p m).2.1 y b) i j).im|) <
      1 - ((∑ b, ((p m).2.1 y b)ᴴ * (p m).2.1 y b) i i).re :=
    eventually_all.2 fun y => eventually_all.2 fun i =>
      ev (continuous_dom (fun q : Data X Y A B dA dB => q.2.1 y) (fun _ => by fun_prop) i)
        (continuous_const.sub (continuous_diag (fun q : Data X Y A B dA dB => q.2.1 y)
          (fun _ => by fun_prop) i)) (hB y i)
  filter_upwards [e1, e2, e3, e4] with m h1 h2 h3 h4
  refine ⟨one_pos, h1, htot, fun x i => (h3 x i).le, fun y i => (h4 y i).le, ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  convert h2 using 1
  ring

end Limit

section Round

/-- Round a complex number to a Gaussian integer at scale `n`. -/
noncomputable def rnd (n : ℝ) (z : ℂ) : ℂ := ⟨round (n * z.re), round (n * z.im)⟩

lemma isGI_rnd (n : ℝ) (z : ℂ) : IsGI (rnd n z) := ⟨_, _, rfl⟩

lemma tendsto_round_div (x : ℝ) :
    Tendsto (fun m : ℕ => (round (((m : ℝ) + 1) * x) : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 x) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun m : ℕ => x - 1 / ((m : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub h0
  have hu : Tendsto (fun m : ℕ => x + 1 / ((m : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun m => ?_) (fun m => ?_)
  all_goals
    have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hr := abs_sub_round (((m : ℝ) + 1) * x)
    rw [abs_le] at hr
  · rw [le_div_iff₀ hn, show (x - 1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = ((m : ℝ) + 1) * x - 1 by
      field_simp]
    linarith
  · rw [div_le_iff₀ hn, show (x + 1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = ((m : ℝ) + 1) * x + 1 by
      field_simp]
    linarith

lemma tendsto_rnd (z : ℂ) :
    Tendsto (fun m : ℕ => (((((m : ℝ) + 1)⁻¹ : ℝ)) : ℂ) • rnd ((m : ℝ) + 1) z) atTop (𝓝 z) := by
  have h := (Complex.equivRealProdCLM.symm.continuous.tendsto (z.re, z.im)).comp
    ((tendsto_round_div z.re).prodMk_nhds (tendsto_round_div z.im))
  convert h using 1
  funext m
  apply Complex.ext <;>
    simp [rnd, Complex.equivRealProdCLM_symm_apply, div_eq_inv_mul]

end Round

section Complete

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

lemma total_pos_of_lt {G : Game X Y A B} {p : Corr X Y A B} {c : ℝ} (hc0 : 0 ≤ c)
    (h : c < G.winProb p) : 0 < G.total := by
  have h0 : 0 ≤ G.total := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => G.w_nonneg x y
  refine lt_of_le_of_ne h0 fun he => ?_
  have : G.winProb p = 0 := by simp [Game.winProb, Game.μ, ← he]
  linarith

lemma certNum_corr {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (G : Game X Y A B) (S : QStrategy X Y A B ιA ιB) (htot : 0 < G.total) :
    certNum G (fun x a => (S.alice x).E a) (fun y b => (S.bob y).E b) S.ψ =
      G.total * G.winProb S.corr := by
  simp only [certNum, Game.winProb, Game.μ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ htot.ne']
  rfl

/-- **Completeness**: below the entangled value, Gaussian-integer data satisfying the real
conditions exist. -/
theorem exists_realGood (G : Game X Y A B) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < G.qValue) :
    ∃ (dA dB T : ℕ) (K : X → A → Matrix (Fin dA) (Fin dA) ℂ)
      (L : Y → B → Matrix (Fin dB) (Fin dB) ℂ) (v : Fin dA × Fin dB → ℂ),
      (∀ x a r i, IsGI (K x a r i)) ∧ (∀ y b s j, IsGI (L y b s j)) ∧ (∀ p, IsGI (v p)) ∧
      RealGood G c (T : ℝ) K L v := by
  obtain ⟨dA, dB, S, hS⟩ := G.exists_qStrategy_fin_gt hc0 hc
  set W := G.winProb S.corr with hW
  have htot := total_pos_of_lt hc0 hS
  have hW0 : 0 < W := lt_of_le_of_lt hc0 hS
  set σ : ℝ := (1 + c / W) / 2 with hσ
  have hcW : c / W < 1 := (div_lt_one hW0).2 hS
  have hσ0 : 0 < σ := by have := div_nonneg hc0 hW0.le; rw [hσ]; linarith
  have hσ1 : σ < 1 := by rw [hσ]; linarith
  have hσW : c < σ * σ * W := by
    have e : σ * σ * W - c = W * ((1 - c / W) / 2) ^ 2 := by
      rw [hσ]; field_simp; ring
    have : 0 < W * ((1 - c / W) / 2) ^ 2 := by
      have : 0 < 1 - c / W := by linarith
      positivity
    linarith
  choose BA hBA using fun x a =>
    posSemidef_iff_eq_conjTranspose_mul_self.mp ((S.alice x).posSemidef a)
  choose BB hBB using fun y b =>
    posSemidef_iff_eq_conjTranspose_mul_self.mp ((S.bob y).posSemidef b)
  set r := Real.sqrt σ with hr
  have hr2 : r ^ 2 = σ := Real.sq_sqrt hσ0.le
  let p0 : Data X Y A B dA dB :=
    (fun x a => (r : ℂ) • BA x a, fun y b => (r : ℂ) • BB y b, S.ψ)
  have hKA : ∀ x a, (p0.1 x a)ᴴ * p0.1 x a = (σ : ℂ) • (S.alice x).E a := by
    intro x a
    simp only [p0, conjTranspose_smul_mul_self, hr2, hBA]
  have hKB : ∀ y b, (p0.2.1 y b)ᴴ * p0.2.1 y b = (σ : ℂ) • (S.bob y).E b := by
    intro y b
    simp only [p0, conjTranspose_smul_mul_self, hr2, hBB]
  have hsA : ∀ x, ∑ a, (p0.1 x a)ᴴ * p0.1 x a = (σ : ℂ) • 1 := by
    intro x
    simp only [hKA, ← Finset.smul_sum, (S.alice x).sum_eq_one]
  have hsB : ∀ y, ∑ b, (p0.2.1 y b)ᴴ * p0.2.1 y b = (σ : ℂ) • 1 := by
    intro y
    simp only [hKB, ← Finset.smul_sum, (S.bob y).sum_eq_one]
  have hvv : (star p0.2.2 ⬝ᵥ p0.2.2).re = 1 := by
    simp only [p0, S.norm_ψ, Complex.one_re]
  let ρ : ℕ → ℂ → ℂ := fun m z => (((((m : ℝ) + 1)⁻¹ : ℝ)) : ℂ) • rnd ((m : ℝ) + 1) z
  let p : ℕ → Data X Y A B dA dB := fun m =>
    (fun x a => fun i j => ρ m (p0.1 x a i j), fun y b => fun i j => ρ m (p0.2.1 y b i j),
      fun k => ρ m (p0.2.2 k))
  have hp : Tendsto p atTop (𝓝 p0) := by
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
    · exact tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun i =>
        tendsto_pi_nhds.2 fun j => tendsto_rnd _
    · exact tendsto_pi_nhds.2 fun y => tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun i =>
        tendsto_pi_nhds.2 fun j => tendsto_rnd _
    · exact tendsto_pi_nhds.2 fun k => tendsto_rnd _
  have hdom : ∀ {d : ℕ} (i : Fin d), ∑ j, (if i = j then 0 else
      |(((σ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j).re| +
      |(((σ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j).im|) <
      1 - (((σ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i i).re := by
    intro d i
    have : ∀ j, (if i = j then 0 else
        |(((σ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j).re| +
        |(((σ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j).im|) = 0 := by
      intro j
      split_ifs with h
      · rfl
      · simp [smul_apply, one_apply_ne h]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_const_zero]
    simp only [smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re]
    linarith
  have hcert : c * (star p0.2.2 ⬝ᵥ p0.2.2).re * G.total < certNum G
      (fun x a => (p0.1 x a)ᴴ * p0.1 x a) (fun y b => (p0.2.1 y b)ᴴ * p0.2.1 y b) p0.2.2 := by
    have e := certNum_smul G (fun x a => (S.alice x).E a) (fun y b => (S.bob y).E b) S.ψ σ σ 1
    simp only [Complex.ofReal_one, one_smul, one_pow, mul_one] at e
    simp only [hKA, hKB, hvv]
    rw [show p0.2.2 = S.ψ from rfl, e, certNum_corr G S htot]
    nlinarith
  have hev := eventually_realGood G c hp (by rw [hvv]; exact one_pos) htot
    (fun x i => by rw [hsA]; exact hdom i) (fun y i => by rw [hsB]; exact hdom i) hcert
  obtain ⟨m, hm⟩ := hev.exists
  set t : ℝ := (m : ℝ) + 1 with ht
  have ht0 : 0 < t := by positivity
  have hgi : ∀ z : ℂ, IsGI ((t : ℂ) * ρ m z) := by
    intro z
    have : (t : ℂ) * ρ m z = rnd t z := by
      simp only [ρ, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← ht,
        mul_inv_cancel₀ ht0.ne', Complex.ofReal_one, one_mul]
    rw [this]
    exact isGI_rnd _ _
  refine ⟨dA, dB, (m + 1) ^ 2, fun x a => (t : ℂ) • (p m).1 x a,
    fun y b => (t : ℂ) • (p m).2.1 y b, (t : ℂ) • (p m).2.2,
    fun x a r i => hgi _, fun y b s j => hgi _, fun k => hgi _, ?_⟩
  have := hm.scale ht0
  convert this using 2
  push_cast
  ring

end Complete

/-- **Stage 1**: the threshold is below the entangled value iff the checker accepts some
witness. -/
theorem gt_iff_exists_witness (C : CGame) (a b : ℕ) :
    (a : ℝ) / (b + 1) < C.qValue ↔ ∃ w, check C a b w = true := by
  constructor
  · intro h
    obtain ⟨dA, dB, T, K, L, v, hK, hL, hv, hg⟩ := exists_realGood C.toGame (by positivity) h
    exact exists_check_of_realGood C K L v a b T hK hL hv hg
  · rintro ⟨w, hw⟩
    unfold check at hw
    rw [decide_eq_true_iff, Raw.ok_iff] at hw
    exact hw.lt_qValue

end Semidecide
end MIPStar
