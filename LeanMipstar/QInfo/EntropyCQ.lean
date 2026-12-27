import LeanMipstar.QInfo.EntropyRel

/-!
# Classical-quantum states: chain rule for relative entropy (BVY, Section 4.1)

* `klDiv P Q`: classical relative entropy `D(P‖Q) = ∑ₓ P(x) log (P(x)/Q(x))`, `⊤` when
  `P(x) > 0 = Q(x)` for some `x`. (To be identified later with the classical KL divergence of
  `LeanMipstar/ParRep/KL.lean`, which this file does not import.)
* `relEnt_cqState`: `prop:divergence_chain_rule` (BVY line 934), and its "in particular".
* `prop:mutual-information-classical` (BVY line 963) is `mutualInfo_cqState` in `EntropyMI.lean`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

lemma ereal_coe_finset_sum {X : Type*} (s : Finset X) (f : X → ℝ) :
    ((∑ x ∈ s, f x : ℝ) : EReal) = ∑ x ∈ s, (f x : EReal) :=
  map_sum (⟨⟨((↑) : ℝ → EReal), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s

variable {X : Type*} [Fintype X] [DecidableEq X]

open Classical in
/-- **Classical relative entropy** `D(P‖Q) = ∑ₓ P(x) log (P(x)/Q(x))` (BVY line 934), base
`entLogBase`, `+∞` unless `Q(x) = 0 → P(x) = 0`. -/
noncomputable def klDiv (P Q : X → ℝ) : EReal :=
  if ∀ x, Q x = 0 → P x = 0 then ((∑ x, P x * Real.logb entLogBase (P x / Q x) : ℝ) : EReal)
  else ⊤

lemma klDiv_ne_bot (P Q : X → ℝ) : klDiv P Q ≠ ⊥ := by
  unfold klDiv; split_ifs <;> simp

/-- Classical Gibbs inequality: `D(P‖Q) ≥ 0` for probability distributions. -/
theorem klDiv_nonneg {P Q : X → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) : 0 ≤ klDiv P Q := by
  unfold klDiv
  split_ifs with h
  · refine EReal.coe_nonneg.mpr ?_
    have key : ∀ x, 1 * (P x - Q x) / Real.log entLogBase ≤
        P x * Real.logb entLogBase (P x / Q x) := by
      intro x
      have := klein_scalar zero_le_one (hP x) (hQ x) (fun h0 => by rw [h x h0, mul_zero])
      by_cases hp0 : P x = 0
      · rw [hp0] at this ⊢; simpa using this
      by_cases hq0 : Q x = 0
      · exact absurd (h x hq0) hp0
      rw [Real.logb_div hp0 hq0]
      convert this using 1 <;> ring
    calc (0 : ℝ) = ∑ x, 1 * (P x - Q x) / Real.log entLogBase := by
          rw [← Finset.sum_div]; simp [Finset.sum_sub_distrib, hP1, hQ1]
      _ ≤ _ := Finset.sum_le_sum fun x _ => key x
  · exact le_top

/-! ### Eigenbases of block-diagonal matrices -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Fintype k] [DecidableEq k]

/-- The vector `|x⟩ ⊗ v`. -/
def blockVec (x : X) (v : ι → ℂ) : X × ι → ℂ := fun ya => if ya.1 = x then v ya.2 else 0

/-- The `x`-th block of a vector on `X × ι`. -/
def blockOf (v : X × ι → ℂ) (x : X) : ι → ℂ := fun a => v (x, a)

lemma cqState_mulVec (P : X → ℝ) (ρ : X → Matrix ι ι ℂ) (v : X × ι → ℂ) (z : X) (a : ι) :
    (cqState P ρ *ᵥ v) (z, a) = (P z : ℂ) * (ρ z *ᵥ blockOf v z) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, cqState_apply, blockOf, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single z (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp [Finset.mul_sum, mul_assoc]

lemma blockOf_blockVec (x z : X) (v : ι → ℂ) :
    blockOf (blockVec x v) z = if z = x then v else 0 := by
  ext a; simp only [blockOf, blockVec]; split_ifs <;> simp

lemma cqState_mulVec_blockVec (P : X → ℝ) (ρ : X → Matrix ι ι ℂ) (x : X) (v : ι → ℂ) :
    cqState P ρ *ᵥ blockVec x v = blockVec x ((P x : ℂ) • (ρ x *ᵥ v)) := by
  ext ⟨z, a⟩
  rw [cqState_mulVec, blockOf_blockVec]
  simp only [blockVec]
  split_ifs with h
  · subst h; simp
  · simp

lemma star_blockVec_dotProduct (x y : X) (u v : ι → ℂ) :
    star (blockVec x u) ⬝ᵥ blockVec y v = if x = y then star u ⬝ᵥ v else 0 := by
  simp only [dotProduct, Fintype.sum_prod_type, blockVec, Pi.star_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-- The eigenbasis `|x⟩ ⊗ uᵢˣ` of a classical-quantum state. -/
def cqEigen (P : X → ℝ) (ρ : X → Matrix ι ι ℂ) (E : ∀ x, EigenONB (ρ x) k) :
    EigenONB (cqState P ρ) (X × k) where
  vec xi := blockVec xi.1 ((E xi.1).vec xi.2)
  val xi := P xi.1 * (E xi.1).val xi.2
  orth xi yj := by
    rw [star_blockVec_dotProduct]
    by_cases h : xi.1 = yj.1
    · obtain ⟨x, i⟩ := xi; obtain ⟨y, j⟩ := yj
      simp only at h; subst h
      rw [if_pos rfl, (E x).orth]; simp
    · rw [if_neg h, if_neg (fun e => h (congrArg Prod.fst e))]
  complete := by
    ext ⟨z, a⟩ ⟨z', b⟩
    simp only [Matrix.sum_apply, vecMulVec_apply, Fintype.sum_prod_type, blockVec, Pi.star_apply]
    rw [Finset.sum_eq_single z (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    by_cases h : z' = z
    · subst h
      have := congrFun (congrFun (E z').complete a) b
      simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply] at this
      simpa [one_apply] using this
    · simp [h, one_apply, Ne.symm h]
  eigen xi := by
    rw [cqState_mulVec_blockVec, (E xi.1).eigen, smul_smul]
    ext ⟨y, a⟩
    simp only [blockVec, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring

lemma blockOf_sub (v w : X × ι → ℂ) (x : X) : blockOf (v - w) x = blockOf v x - blockOf w x :=
  rfl

/-- Kernel characterisation of support inclusion for classical-quantum states. -/
theorem suppLE_cqState_iff {P Q : X → ℝ} {ρ σ : X → Matrix ι ι ℂ} (hρ : ∀ x, ρ x ≠ 0) :
    SuppLE (cqState P ρ) (cqState Q σ) ↔ ∀ x, P x ≠ 0 → Q x ≠ 0 ∧ SuppLE (ρ x) (σ x) := by
  constructor
  · intro h x hx
    have hblk : ∀ w : ι → ℂ, (Q x : ℂ) • (σ x *ᵥ w) = 0 → ρ x *ᵥ w = 0 := by
      intro w hw
      have h1 := h (blockVec x w) (by rw [cqState_mulVec_blockVec, hw]; ext; simp [blockVec])
      rw [cqState_mulVec_blockVec] at h1
      have h2 : blockOf (blockVec x ((P x : ℂ) • (ρ x *ᵥ w))) x = blockOf 0 x :=
        congrArg (fun v => blockOf v x) h1
      rw [blockOf_blockVec, if_pos rfl] at h2
      have h3 : (P x : ℂ) • (ρ x *ᵥ w) = 0 := by
        rw [h2]; ext; simp [blockOf]
      exact (smul_eq_zero.1 h3).resolve_left (by exact_mod_cast hx)
    refine ⟨fun hq => hρ x ?_, fun w hw => hblk w (by rw [hw, smul_zero])⟩
    ext a b
    have := hblk (Pi.single b 1) (by rw [hq]; simp)
    have := congrFun this a
    simpa [mulVec_single_one] using this
  · intro h v hv
    ext ⟨z, a⟩
    rw [cqState_mulVec]
    by_cases hp : P z = 0
    · simp [hp]
    obtain ⟨hq, hs⟩ := h z hp
    have : σ z *ᵥ blockOf v z = 0 := by
      ext b
      have := congrFun hv (z, b)
      rw [cqState_mulVec] at this
      simpa [hq] using this
    rw [hs _ this]; simp

/-- `t log (c a) = t (log c + log a)` whenever `c ≠ 0` and `a ≠ 0` wherever `t ≠ 0`. -/
lemma mul_logb_mul_of {t c a : ℝ} (hc : c ≠ 0) (h : t ≠ 0 → a ≠ 0) :
    t * Real.logb entLogBase (c * a) =
      t * Real.logb entLogBase c + t * Real.logb entLogBase a := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Real.logb_mul hc (h ht), mul_add]

/-- The finite part of the chain rule. -/
theorem relEntReal_cqState {P Q : X → ℝ} {ρ σ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensity (ρ x)) (hσ : ∀ x, IsDensity (σ x))
    (h : ∀ x, P x ≠ 0 → Q x ≠ 0 ∧ SuppLE (ρ x) (σ x)) :
    relEntReal (cqState P ρ) (cqState Q σ) =
      ∑ x, P x * Real.logb entLogBase (P x / Q x) + ∑ x, P x * relEntReal (ρ x) (σ x) := by
  set E : ∀ x, EigenONB (ρ x) ι := fun x => eigenONB (hρ x).isHermitian
  set F : ∀ x, EigenONB (σ x) ι := fun x => eigenONB (hσ x).isHermitian
  have hherm : ∀ (R : X → Matrix ι ι ℂ), (∀ x, (R x).IsHermitian) → ∀ (p : X → ℝ),
      (cqState p R).IsHermitian := by
    intro R hR p
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [conjTranspose_apply, cqState_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, if_pos rfl, star_mul', ← conjTranspose_apply, (hR x).eq]; simp
    · rw [if_neg (Ne.symm hxy), if_neg hxy, star_zero]
  rw [relEntReal_eq (hherm ρ (fun x => (hρ x).isHermitian) P)
    (hherm σ (fun x => (hσ x).isHermitian) Q) (cqEigen P ρ E) (cqEigen Q σ F)]
  simp only [Fintype.sum_prod_type, cqEigen]
  -- the block terms
  have hρF : ∀ x j, (star (blockVec x ((F x).vec j)) ⬝ᵥ
      (cqState P ρ *ᵥ blockVec x ((F x).vec j))).re =
      P x * (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re := by
    intro x j
    rw [cqState_mulVec_blockVec, star_blockVec_dotProduct, if_pos rfl, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
  simp only [hρF]
  have trE : ∀ x, ∑ i, (E x).val i = 1 := by
    intro x; rw [← (E x).trace_re, (hρ x).2, Complex.one_re]
  have trF : ∀ x, ∑ j, (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re = 1 := by
    intro x; rw [← Complex.re_sum, ← (F x).trace_eq, (hρ x).2, Complex.one_re]
  have zF : ∀ x, P x ≠ 0 → ∀ j, (F x).val j = 0 →
      (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re = 0 := by
    intro x hx j hj
    have : σ x *ᵥ (F x).vec j = 0 := by rw [(F x).eigen, hj]; simp
    rw [(h x hx).2 _ this]; simp
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [relEntReal_eq (hρ x).isHermitian (hσ x).isHermitian (E x) (F x)]
  by_cases hx : P x = 0
  · simp [hx]
  obtain ⟨hq, -⟩ := h x hx
  have t1 : ∑ i, P x * (E x).val i * Real.logb entLogBase (P x * (E x).val i) =
      P x * Real.logb entLogBase (P x) +
        P x * ∑ i, (E x).val i * Real.logb entLogBase ((E x).val i) := by
    have : ∀ i, P x * (E x).val i * Real.logb entLogBase (P x * (E x).val i) =
        (E x).val i * (P x * Real.logb entLogBase (P x)) +
          P x * ((E x).val i * Real.logb entLogBase ((E x).val i)) := by
      intro i
      rw [mul_logb_mul_of hx (fun h0 => by
        intro h1; exact h0 (by rw [h1, mul_zero]))]
      ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.sum_mul,
      trE, one_mul, Finset.mul_sum]
  have t2 : ∑ j, Real.logb entLogBase (Q x * (F x).val j) *
      (P x * (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re) =
      P x * Real.logb entLogBase (Q x) + P x * ∑ j, Real.logb entLogBase ((F x).val j) *
        (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re := by
    have : ∀ j, Real.logb entLogBase (Q x * (F x).val j) *
        (P x * (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re) =
        (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re * (P x * Real.logb entLogBase (Q x)) +
        P x * (Real.logb entLogBase ((F x).val j) *
          (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re) := by
      intro j
      have := mul_logb_mul_of (t := (star ((F x).vec j) ⬝ᵥ (ρ x *ᵥ (F x).vec j)).re) hq
        (a := (F x).val j) (fun ht h0 => ht (zF x hx j h0))
      linear_combination P x * this
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.sum_mul,
      trF, one_mul, Finset.mul_sum]
  rw [t1, t2, Real.logb_div hx hq]
  ring

/-- **`prop:divergence_chain_rule`** (BVY line 934): for `ρ = ∑ₓ P(x)|x⟩⟨x| ⊗ ρₓ` and
`σ = ∑ₓ Q(x)|x⟩⟨x| ⊗ σₓ`, `D(ρ‖σ) = D(P‖Q) + 𝔼_{x∼P} D(ρₓ‖σₓ)`, as an identity in `EReal`
(both sides may be `+∞`). The paper takes `P`, `Q` to be distributions; only nonnegativity of
`P` is used, and the `ρₓ`, `σₓ` are density matrices for every `x`. -/
theorem relEnt_cqState {P Q : X → ℝ} {ρ σ : X → Matrix ι ι ℂ} (hP : ∀ x, 0 ≤ P x)
    (hρ : ∀ x, IsDensity (ρ x)) (hσ : ∀ x, IsDensity (σ x)) :
    relEnt (cqState P ρ) (cqState Q σ) =
      klDiv P Q + ∑ x, (P x : EReal) * relEnt (ρ x) (σ x) := by
  have hne : ∀ x, ρ x ≠ 0 := fun x h0 => by
    have := (hρ x).2; rw [h0, trace_zero] at this; exact zero_ne_one this
  have hnn : ∀ x, 0 ≤ (P x : EReal) * relEnt (ρ x) (σ x) := fun x =>
    mul_nonneg (EReal.coe_nonneg.mpr (hP x)) (relEnt_nonneg (hρ x) (hσ x))
  by_cases h : ∀ x, P x ≠ 0 → Q x ≠ 0 ∧ SuppLE (ρ x) (σ x)
  · have hs : SuppLE (cqState P ρ) (cqState Q σ) := (suppLE_cqState_iff hne).2 h
    have hk : ∀ x, Q x = 0 → P x = 0 := fun x hq => by
      by_contra hp; exact (h x hp).1 hq
    have hterm : ∀ x, (P x : EReal) * relEnt (ρ x) (σ x) =
        ((P x * relEntReal (ρ x) (σ x) : ℝ) : EReal) := by
      intro x
      by_cases hp : P x = 0
      · simp [hp]
      rw [relEnt, if_pos (h x hp).2, ← EReal.coe_mul]
    rw [relEnt, if_pos hs, klDiv, if_pos hk, relEntReal_cqState hρ hσ h]
    simp only [hterm]
    rw [← ereal_coe_finset_sum, ← EReal.coe_add]
  · push_neg at h
    obtain ⟨x, hx, hx'⟩ := h
    have hs : ¬ SuppLE (cqState P ρ) (cqState Q σ) := fun hs => by
      have := (suppLE_cqState_iff hne).1 hs x hx
      by_cases hq : Q x = 0
      · exact this.1 hq
      · exact hx' this.1 this.2
    rw [relEnt, if_neg hs]
    by_cases hq : Q x = 0
    · have hk : ¬ ∀ x, Q x = 0 → P x = 0 := fun hk => hx (hk x hq)
      rw [klDiv, if_neg hk, EReal.top_add_of_ne_bot]
      exact ne_bot_of_le_ne_bot (by simp) (Finset.sum_nonneg fun x _ => hnn x)
    · have htop : (P x : EReal) * relEnt (ρ x) (σ x) = ⊤ := by
        rw [relEnt, if_neg (hx' hq)]
        exact EReal.mul_top_of_pos (EReal.coe_pos.mpr (lt_of_le_of_ne (hP x) (Ne.symm hx)))
      have : ∑ x, (P x : EReal) * relEnt (ρ x) (σ x) = ⊤ := by
        refine top_unique ?_
        rw [← htop]
        exact Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ x)
      rw [this, EReal.add_top_of_ne_bot (klDiv_ne_bot P Q)]

/-- The "in particular" of `prop:divergence_chain_rule`: `D(ρ‖σ) ≥ 𝔼_{x∼P} D(ρₓ‖σₓ)` for
probability distributions `P`, `Q`. -/
theorem relEnt_cqState_ge {P Q : X → ℝ} {ρ σ : X → Matrix ι ι ℂ} (hP : ∀ x, 0 ≤ P x)
    (hQ : ∀ x, 0 ≤ Q x) (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1)
    (hρ : ∀ x, IsDensity (ρ x)) (hσ : ∀ x, IsDensity (σ x)) :
    ∑ x, (P x : EReal) * relEnt (ρ x) (σ x) ≤ relEnt (cqState P ρ) (cqState Q σ) := by
  rw [relEnt_cqState hP hρ hσ]
  exact le_add_of_nonneg_left (klDiv_nonneg hP hQ hP1 hQ1)

end MIPStar.QInfo
