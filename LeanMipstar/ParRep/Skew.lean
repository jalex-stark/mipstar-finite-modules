import LeanMipstar.ParRep.Holenstein

/-!
# Individual coordinates are relatively unaffected by conditioning (BVY, Section 3.2)

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), `eq:delta` (line 683) and `lem:classical_skew`
(line 690), with its proof (lines 700–809).

## The abstract model (`SkewSetup`)

The lemma only uses the following structure of the measure `P` (Section 3.1), which we isolate
in `SkewSetup` (`CondLaw.lean` builds it from an anchored game and a strategy for `Gⁿ`):

* the coordinates `i ∉ C` form a finite type `ι` (`m = |ι|`); coordinate `i` carries the
  dependency-breaking variable `Ωᵢ ∈ O` and the question pair `Qᵢ = (Xᵢ, Yᵢ) ∈ Q`, and the
  pairs `(Ωᵢ, Qᵢ)` are i.i.d. with law `ν` (`claim:ufacts`, item 1);
* the coordinates in `C` carry `T₀ = (X_C, Y_C)` with law `P₀`, independent of the rest;
* given all questions, the answers `V = (A_C, B_C)` have law `K` (`claim:ufacts`, item 2:
  independent of `Ω`);
* the event `W_C` enters through `f = P(W_C | T₀, V) ∈ [0, 1]` (an indicator in BVY, since the
  questions and answers in `C` determine it; a general `f` costs nothing);
* the anchor pair `q_⊥ = (⊥, ⊥)` satisfies `P(Qᵢ = q_⊥ | Ωᵢ) ≥ c` (`c = η α = α²/2` for BVY).

So `Ω = (T₀, (Ωᵢ)ᵢ)`, `R = (Ω, V)`, and `R_{-i} = (T₀, (Ωⱼ)_{j ≠ i}, V)` (`Rm i`).

**Conditional laws.** We use explicit quotients with Lean's convention `t / 0 = 0`
(`P_{Y | X = x}(y) = P_{XY}(x, y) / P_X(x)`, as in BVY line 426), and prove the chain rule
`P_X(x) P_{Y|X=x}(y) = P_{XY}(x, y)` where it is used. All conditional-on-`W_C` laws are
normalised by `P(W_C)`, assumed positive (`hW`).

**Logarithms.** `δ` uses `log₂`, as BVY (via `holenstein_cor43_paper`).

**Constants.** Items 3 and 4 hold with `3√δ / c` and `(3/c + 7)√δ`; for BVY's `c = α²/2` this is
`6√δ/α²` and (for `α ≤ 1`) at most `13√δ/α²` (`CondLaw.lean`).
-/

open Real

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace Skew

/-! ### Generic facts on total variation distance -/

section TV

variable {F G Ω : Type*} [Fintype F] [Fintype G] [Fintype Ω]

/-- Triangle inequality for `tvDist`. -/
theorem tvDist_triangle (P Q R : Ω → ℝ) : tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  gcongr with x
  exact abs_sub_le _ _ _

/-- Distributions (or sub-distributions) are at distance at most `1`. -/
theorem tvDist_le_one {P Q : Ω → ℝ} (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP1 : ∑ x, P x ≤ 1) (hQ1 : ∑ x, Q x ≤ 1) : tvDist P Q ≤ 1 := by
  unfold tvDist
  have h : ∀ x, |P x - Q x| ≤ P x + Q x := fun x =>
    abs_sub_le_iff.2 ⟨by linarith [hQ0 x], by linarith [hP0 x]⟩
  have : ∑ x, |P x - Q x| ≤ ∑ x, (P x + Q x) := Finset.sum_le_sum fun x _ => h x
  rw [Finset.sum_add_distrib] at this
  linarith

/-- `tvDist` is invariant under relabelling the sample space. -/
theorem tvDist_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (P Q : Ω → ℝ) :
    tvDist (P ∘ e) (Q ∘ e) = tvDist P Q := by
  unfold tvDist
  congr 1
  exact Equiv.sum_comp e (fun x => |P x - Q x|)

/-- `lem:trivial`, first part, for a sub-stochastic kernel:
`‖Q_F R_{G|F} - S_F R_{G|F}‖ ≤ ‖Q_F - S_F‖` when `∑_g R(g|f) ≤ 1`. -/
theorem tvDist_jointOf_left_le (Q S : F → ℝ) (R : F → G → ℝ) (hR0 : ∀ f g, 0 ≤ R f g)
    (hR1 : ∀ f, ∑ g, R f g ≤ 1) : tvDist (jointOf Q R) (jointOf S R) ≤ tvDist Q S := by
  simp only [tvDist, jointOf, Fintype.sum_prod_type, ← sub_mul, abs_mul, abs_of_nonneg (hR0 _ _),
    ← Finset.mul_sum]
  gcongr with f
  exact mul_le_of_le_one_right (abs_nonneg _) (hR1 f)

/-- Changing the weights of an average of a bounded quantity:
`∑ a y ≤ ∑ b y + 2 M ‖a - b‖` when `0 ≤ y ≤ M`. -/
theorem sum_mul_le_add_tvDist (a b y : F → ℝ) {M : ℝ} (hy0 : ∀ f, 0 ≤ y f)
    (hyM : ∀ f, y f ≤ M) : ∑ f, a f * y f ≤ ∑ f, b f * y f + 2 * M * tvDist a b := by
  have key : ∀ f, a f * y f ≤ b f * y f + M * |a f - b f| := by
    intro f
    have h1 : (a f - b f) * y f ≤ |a f - b f| * y f :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (hy0 f)
    have h2 : |a f - b f| * y f ≤ |a f - b f| * M :=
      mul_le_mul_of_nonneg_left (hyM f) (abs_nonneg _)
    nlinarith
  calc ∑ f, a f * y f ≤ ∑ f, (b f * y f + M * |a f - b f|) := Finset.sum_le_sum fun f _ => key f
    _ = ∑ f, b f * y f + 2 * M * tvDist a b := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, tvDist]; ring

/-- `a * (b / a) = b` when `0 ≤ b ≤ a` (the chain rule `P_X P_{Y|X} = P_{XY}`). -/
theorem mul_div_of_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : a * (b / a) = b := by
  by_cases ha : a = 0
  · subst ha; linarith [le_antisymm hba hb]
  · field_simp

end TV

/-! ### The model -/

/-- The structure of the measure `P` used by `lem:classical_skew` (see the module docstring). -/
structure SkewSetup (ι O Q T0 V : Type*) [Fintype ι] [Fintype O] [Fintype Q] [Fintype T0]
    [Fintype V] where
  /-- The law of `(Ωᵢ, Qᵢ)` for `i ∉ C`. -/
  ν : O → Q → ℝ
  /-- The law of `T₀ = (X_C, Y_C)`. -/
  P0 : T0 → ℝ
  /-- The law of the answers `V = (A_C, B_C)` given the questions `(T₀, (Qᵢ)ᵢ)`. -/
  K : T0 → (ι → Q) → V → ℝ
  /-- `P(W_C | T₀, V)`. -/
  f : T0 → V → ℝ
  /-- The anchor question pair `(⊥, ⊥)`. -/
  qbot : Q
  /-- The lower bound on `P(Qᵢ = q_⊥ | Ωᵢ)`. -/
  c : ℝ
  ν_nonneg : ∀ o q, 0 ≤ ν o q
  sum_ν : ∑ o, ∑ q, ν o q = 1
  P0_nonneg : ∀ t, 0 ≤ P0 t
  sum_P0 : ∑ t, P0 t = 1
  K_nonneg : ∀ t q v, 0 ≤ K t q v
  sum_K : ∀ t q, ∑ v, K t q v = 1
  f_nonneg : ∀ t v, 0 ≤ f t v
  f_le_one : ∀ t v, f t v ≤ 1
  c_pos : 0 < c
  c_le_one : c ≤ 1
  ν_qbot : ∀ o, c * ∑ q, ν o q ≤ ν o qbot

namespace SkewSetup

variable {ι O Q T0 V : Type*} [Fintype ι] [Fintype O] [Fintype Q] [Fintype T0] [Fintype V]
  [DecidableEq ι] [DecidableEq O] [DecidableEq Q] [DecidableEq T0] [DecidableEq V]
  (S : SkewSetup ι O Q T0 V)

/-- `P_{Ωᵢ}`. -/
noncomputable def νO (o : O) : ℝ := ∑ q, S.ν o q

/-- `P_{Qᵢ} = P_{XᵢYᵢ}`. -/
noncomputable def νQ (q : Q) : ℝ := ∑ o, S.ν o q

/-- `P_{ΩᵢQᵢ}` as a function on pairs. -/
def νOQ (p : O × Q) : ℝ := S.ν p.1 p.2

/-- `P_{Qᵢ | Ωᵢ = o}`; where `P(Ωᵢ = o) = 0` (never sampled) we use the point mass at `q_⊥`,
so that it is a probability distribution for every `o`. -/
noncomputable def κ (o : O) (q : Q) : ℝ :=
  if S.νO o = 0 then (if q = S.qbot then 1 else 0) else S.ν o q / S.νO o

theorem νO_nonneg (o : O) : 0 ≤ S.νO o := Finset.sum_nonneg fun q _ => S.ν_nonneg o q

theorem ν_le_νO (o : O) (q : Q) : S.ν o q ≤ S.νO o :=
  Finset.single_le_sum (fun q _ => S.ν_nonneg o q) (Finset.mem_univ q)

theorem ν_le_νQ (o : O) (q : Q) : S.ν o q ≤ S.νQ q :=
  Finset.single_le_sum (fun o _ => S.ν_nonneg o q) (Finset.mem_univ o)

theorem κ_nonneg (o : O) (q : Q) : 0 ≤ S.κ o q := by
  unfold κ
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (S.ν_nonneg o q) (S.νO_nonneg o)

theorem sum_κ (o : O) : ∑ q, S.κ o q = 1 := by
  unfold κ
  split_ifs with h
  · simp
  · rw [← Finset.sum_div]; exact div_self h

theorem νO_mul_κ (o : O) (q : Q) : S.νO o * S.κ o q = S.ν o q := by
  unfold κ
  split_ifs with h
  · rw [h, zero_mul]; linarith [S.ν_le_νO o q, S.ν_nonneg o q]
  · rw [h, zero_mul]; linarith [S.ν_le_νO o q, S.ν_nonneg o q]
  · field_simp

theorem c_le_κ (o : O) : S.c ≤ S.κ o S.qbot := by
  unfold κ
  by_cases h : S.νO o = 0
  · rw [if_pos h, if_pos rfl]; exact S.c_le_one
  · rw [if_neg h, le_div_iff₀ (lt_of_le_of_ne (S.νO_nonneg o) (Ne.symm h))]; exact S.ν_qbot o

theorem sum_νO : ∑ o, S.νO o = 1 := S.sum_ν

theorem νOQ_eq : S.νOQ = jointOf S.νO S.κ := by
  funext p; simp only [νOQ, jointOf, νO_mul_κ]

theorem νQ_eq (q : Q) : S.νQ q = ∑ o, S.νO o * S.κ o q := by
  simp only [νQ, νO_mul_κ]

/-- The data of `cor:hol` for item 2: `T = Ω = (T₀, (Ωᵢ)ᵢ)`, `Uᵢ = (Xᵢ, Yᵢ)`,
`V = (A_C, B_C)`, `W = W_C`. -/
noncomputable def hol : HolSetup ι (fun _ => Q) (T0 × (ι → O)) V where
  PT t := S.P0 t.1 * ∏ j, S.νO (t.2 j)
  PU i t q := S.κ (t.2 i) q
  PV t q v := S.K t.1 q v
  f t _ v := S.f t.1 v
  PT_nonneg t := mul_nonneg (S.P0_nonneg _) (Finset.prod_nonneg fun j _ => S.νO_nonneg _)
  sum_PT := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun _ o => S.νO o)]
    simp [S.sum_νO, S.sum_P0]
  PU_nonneg i t q := S.κ_nonneg _ _
  sum_PU i t := S.sum_κ _
  PV_nonneg t q v := S.K_nonneg _ _ _
  sum_PV t q := S.sum_K _ _
  f_nonneg t _ v := S.f_nonneg _ _
  f_le_one t _ v := S.f_le_one _ _

/-- `P(W_C)`. -/
noncomputable def pW : ℝ := S.hol.pW

/-- BVY `eq:delta` (line 683):
`δ = (1/m) (log₂ (1 / P(W_C)) + log₂ |𝒱|)`, where `𝒱` is the range of `(A_C, B_C)`
(`|𝒱| = (|𝒜||ℬ|)^{|C|}`, so `log₂ |𝒱| = |C| log₂ |𝒜||ℬ|`). -/
noncomputable def δ : ℝ :=
  (1 / Fintype.card ι) * (logb 2 (1 / S.pW) + logb 2 (Fintype.card V))

/-! ### `R_{-i}` and the laws conditioned on `W_C` -/

/-- The values of `R_{-i} = (T₀, (Ωⱼ)_{j ≠ i}, A_C, B_C)`. -/
abbrev Rm (ι O T0 V : Type*) (i : ι) := T0 × ({ j // j ≠ i } → O) × V

/-- Reassemble `R = (Ω, V)` from `Ωᵢ = o` and `R_{-i} = r`. -/
def ins (i : ι) (o : O) (r : Rm ι O T0 V i) : (T0 × (ι → O)) × V :=
  ((r.1, (Equiv.funSplitAt i O).symm (o, r.2.1)), r.2.2)

@[simp] theorem ins_at (i : ι) (o : O) (r : Rm ι O T0 V i) : (ins i o r).1.2 i = o := by
  simp [ins]

theorem ins_ne (i : ι) (o : O) (r : Rm ι O T0 V i) (j : { j // j ≠ i }) :
    (ins i o r).1.2 j = r.2.1 j := by
  simp [ins, j.2]

/-- `R ≃ (Ωᵢ, R_{-i})`. -/
def insEquiv (i : ι) : O × Rm ι O T0 V i ≃ (T0 × (ι → O)) × V where
  toFun p := ins i p.1 p.2
  invFun s := ((Equiv.funSplitAt i O s.1.2).1, (s.1.1, (Equiv.funSplitAt i O s.1.2).2, s.2))
  left_inv p := by
    rcases p with ⟨o, t, w, v⟩
    simp [ins]
  right_inv s := by
    rcases s with ⟨⟨t, ω⟩, v⟩
    simp only [ins, Prod.mk.eta, Equiv.symm_apply_apply]

/-- `R × Qᵢ ≃ (Ωᵢ, Qᵢ) × R_{-i}`. -/
def insEquivQ (i : ι) : (O × Q) × Rm ι O T0 V i ≃ ((T0 × (ι → O)) × V) × Q where
  toFun p := (ins i p.1.1 p.2, p.1.2)
  invFun s := ((((insEquiv i).symm s.1).1, s.2), ((insEquiv i).symm s.1).2)
  left_inv p := by
    rcases p with ⟨⟨o, q⟩, r⟩
    have : (insEquiv i).symm (ins i o r) = (o, r) := (insEquiv i).symm_apply_apply (o, r)
    simp only [this]
  right_inv s := by
    rcases s with ⟨s, q⟩
    have : ins i ((insEquiv i).symm s).1 ((insEquiv i).symm s).2 = s :=
      (insEquiv i).apply_symm_apply s
    simp only [this]

theorem sum_ins (i : ι) (φ : (T0 × (ι → O)) × V → ℝ) :
    ∑ s, φ s = ∑ o, ∑ r, φ (ins i o r) := by
  rw [← Equiv.sum_comp (insEquiv i), Fintype.sum_prod_type]; rfl

/-- `P_{Ωᵢ Qᵢ R_{-i} | W_C}` on `(O × Q) × R_{-i}`. -/
noncomputable def lawOQR (i : ι) (p : (O × Q) × Rm ι O T0 V i) : ℝ :=
  S.hol.QTVU i (ins i p.1.1 p.2, p.1.2)

/-- `P_{Ωᵢ Qᵢ | W_C}` (the law in item 1). -/
noncomputable def lawOQ (i : ι) (p : O × Q) : ℝ := ∑ r, S.lawOQR i (p, r)

/-- `P_{Ωᵢ | W_C}`. -/
noncomputable def lawO (i : ι) (o : O) : ℝ := ∑ r, S.hol.QTV (ins i o r)

/-- `P_{Qᵢ | W_C}`, i.e. `P(Qᵢ = q, W_C) / P(W_C)`. -/
noncomputable def lawQ (i : ι) (q : Q) : ℝ := ∑ o, ∑ r, S.lawOQR i ((o, q), r)

/-- `P_{R_{-i} | Ωᵢ = o, W_C}`. -/
noncomputable def condRO (i : ι) (o : O) (r : Rm ι O T0 V i) : ℝ :=
  S.hol.QTV (ins i o r) / S.lawO i o

/-- `P_{R_{-i} | Qᵢ = q, W_C}` (`= P(R_{-i} = r, Qᵢ = q, W_C) / P(Qᵢ = q, W_C)`); for
`q = q_⊥` this is `P_{R_{-i} | Xᵢ = ⊥, Yᵢ = ⊥, W_C}`. -/
noncomputable def condRQ (i : ι) (q : Q) (r : Rm ι O T0 V i) : ℝ :=
  (∑ o, S.lawOQR i ((o, q), r)) / S.lawQ i q

/-! ### Basic facts on the laws -/

/-- The unnormalised weight of `(T₀, Ω, Q, V)` together with `W_C`. -/
noncomputable def Fz (t0 : T0) (ω : ι → O) (u : ι → Q) (v : V) : ℝ :=
  S.P0 t0 * (∏ j, S.ν (ω j) (u j)) * S.K t0 u v * S.f t0 v

theorem Fz_nonneg (t0 ω u v) : 0 ≤ S.Fz t0 ω u v :=
  mul_nonneg (mul_nonneg (mul_nonneg (S.P0_nonneg _)
    (Finset.prod_nonneg fun _ _ => S.ν_nonneg _ _)) (S.K_nonneg _ _ _)) (S.f_nonneg _ _)

theorem joint_f_eq (t : T0 × (ι → O)) (u : ι → Q) (v : V) :
    S.hol.joint t u v * S.hol.f t u v = S.Fz t.1 t.2 u v := by
  simp only [HolSetup.joint, hol, prodDist, Fz]
  have : (∏ j, S.νO (t.2 j)) * ∏ j, S.κ (t.2 j) (u j) = ∏ j, S.ν (t.2 j) (u j) := by
    rw [← Finset.prod_mul_distrib]; simp only [νO_mul_κ]
  rw [← this]; ring

theorem Q_eq (t : T0 × (ι → O)) (u : ι → Q) (v : V) :
    S.hol.Q t u v = S.Fz t.1 t.2 u v / S.pW := by
  rw [HolSetup.Q, joint_f_eq]; rfl

theorem pW_eq : S.pW = ∑ t0, ∑ ω, ∑ u, ∑ v, S.Fz t0 ω u v := by
  simp only [pW, HolSetup.pW, joint_f_eq, Fintype.sum_prod_type]

theorem sum_ins_eq (i : ι) (o : O) (φ : (T0 × (ι → O)) × V → ℝ) :
    ∑ r, φ (ins i o r) = ∑ s, if s.1.2 i = o then φ s else 0 := by
  rw [sum_ins i]
  simp only [ins_at]
  rw [Finset.sum_eq_single o]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- `P(W_C | (Ωⱼ, Qⱼ)ⱼ)`, the event weight for `lem:hol` in item 1. -/
noncomputable def gW (w : ι → O × Q) : ℝ :=
  ∑ t0, ∑ v, S.P0 t0 * S.K t0 (fun j => (w j).2) v * S.f t0 v

theorem sum_arrowProd (φ : (ι → O × Q) → ℝ) :
    ∑ w, φ w = ∑ ω : ι → O, ∑ u : ι → Q, φ (fun j => (ω j, u j)) := by
  rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => O) (fun _ => Q)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

theorem prodDist_gW (ω : ι → O) (u : ι → Q) :
    prodDist (fun _ : ι => S.νOQ) (fun j => (ω j, u j)) * S.gW (fun j => (ω j, u j)) =
      ∑ t0, ∑ v, S.Fz t0 ω u v := by
  simp only [prodDist, gW, νOQ, Fz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t0 _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- `P(W_C)` computed through the product law of `(Ωᵢ, Qᵢ)ᵢ`. -/
theorem probW_eq : probW (fun _ : ι => S.νOQ) S.gW = S.pW := by
  rw [probW, sum_arrowProd, pW_eq]
  simp only [prodDist_gW]
  exact (Finset.sum_congr rfl fun ω _ => Finset.sum_comm).trans Finset.sum_comm

/-- `P_{ΩᵢQᵢ|W}` is the `i`-th marginal of `P_{(ΩⱼQⱼ)ⱼ | W}` (the law in `lem:hol`). -/
theorem lawOQ_eq_marginal (i : ι) :
    S.lawOQ i = marginal (condW (fun _ : ι => S.νOQ) S.gW) i := by
  funext ⟨o, q⟩
  simp only [marginal, condW, probW_eq, Finset.sum_filter]
  rw [sum_arrowProd]
  simp only [prodDist_gW, Prod.mk.injEq]
  simp only [lawOQ, lawOQR, HolSetup.QTVU, marginal, Q_eq, Finset.sum_filter]
  rw [sum_ins_eq i o (fun s => ∑ u, if u i = q then S.Fz s.1.1 s.1.2 u s.2 / S.pW else 0)]
  simp only [Fintype.sum_prod_type]
  set G : T0 → (ι → O) → (ι → Q) → V → ℝ := fun t0 ω u v =>
    if ω i = o ∧ u i = q then S.Fz t0 ω u v / S.pW else 0 with hG
  have hL : ∀ t0 ω v, (if ω i = o then ∑ u, (if u i = q then S.Fz t0 ω u v / S.pW else 0)
      else 0) = ∑ u, G t0 ω u v := by
    intro t0 ω v
    by_cases h : ω i = o <;> simp [hG, h]
  have hR : ∀ ω u, (if ω i = o ∧ u i = q then (∑ t0, ∑ v, S.Fz t0 ω u v) / S.pW else 0) =
      ∑ t0, ∑ v, G t0 ω u v := by
    intro ω u
    by_cases h : ω i = o ∧ u i = q
    · simp only [hG, if_pos h, Finset.sum_div]
    · simp [hG, h]
  simp only [hL, hR]
  calc ∑ t0, ∑ ω, ∑ v, ∑ u, G t0 ω u v = ∑ t0, ∑ ω, ∑ u, ∑ v, G t0 ω u v :=
        Finset.sum_congr rfl fun t0 _ => Finset.sum_congr rfl fun ω _ => Finset.sum_comm
    _ = ∑ ω, ∑ t0, ∑ u, ∑ v, G t0 ω u v := Finset.sum_comm
    _ = ∑ ω, ∑ u, ∑ t0, ∑ v, G t0 ω u v := Finset.sum_congr rfl fun ω _ => Finset.sum_comm
variable {S}
variable (hW : 0 < S.pW)
include hW

theorem lawOQR_nonneg (i : ι) (p) : 0 ≤ S.lawOQR i p :=
  marginal_nonneg (fun _ => HolSetup.Q_nonneg hW _ _ _) i _

theorem lawOQ_nonneg (i : ι) (p) : 0 ≤ S.lawOQ i p :=
  Finset.sum_nonneg fun _ _ => lawOQR_nonneg hW i _

theorem lawO_nonneg (i : ι) (o : O) : 0 ≤ S.lawO i o :=
  Finset.sum_nonneg fun _ _ => HolSetup.QTV_nonneg hW _

theorem lawQ_nonneg (i : ι) (q : Q) : 0 ≤ S.lawQ i q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lawOQR_nonneg hW i _

theorem condRO_nonneg (i : ι) (o r) : 0 ≤ S.condRO i o r :=
  div_nonneg (HolSetup.QTV_nonneg hW _) (lawO_nonneg hW i o)

theorem condRQ_nonneg (i : ι) (q r) : 0 ≤ S.condRQ i q r :=
  div_nonneg (Finset.sum_nonneg fun _ _ => lawOQR_nonneg hW i _) (lawQ_nonneg hW i q)

theorem sum_condRO_le (i : ι) (o : O) : ∑ r, S.condRO i o r ≤ 1 := by
  simp only [condRO, ← Finset.sum_div]
  exact div_le_one_of_le₀ le_rfl (lawO_nonneg hW i o)

theorem sum_condRQ_le (i : ι) (q : Q) : ∑ r, S.condRQ i q r ≤ 1 := by
  simp only [condRQ, ← Finset.sum_div]
  rw [Finset.sum_comm]
  exact div_le_one_of_le₀ le_rfl (lawQ_nonneg hW i q)

/-- The chain rule `P_{Ωᵢ|W} P_{R_{-i}|Ωᵢ,W} = P_{Ωᵢ R_{-i}|W}`. -/
theorem lawO_mul_condRO (i : ι) (o : O) (r) :
    S.lawO i o * S.condRO i o r = S.hol.QTV (ins i o r) :=
  mul_div_of_le (HolSetup.QTV_nonneg hW _)
    (Finset.single_le_sum (fun _ _ => HolSetup.QTV_nonneg hW _) (Finset.mem_univ r))

/-- `P_{Ωᵢ | W}` is the `Ωᵢ`-marginal of `P_{ΩᵢQᵢ | W}`. -/
theorem lawO_eq_marginalFst (i : ι) : S.lawO i = marginalFst (S.lawOQ i) := by
  funext o
  simp only [marginalFst, lawOQ, lawOQR, lawO, HolSetup.QTVU]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (sum_marginal _ i).symm

omit hW in
theorem νO_eq_marginalFst : S.νO = marginalFst S.νOQ := rfl

/-- The factorisation behind `eq:classical-skew-2c`:
`P(Ωᵢ = o, Qᵢ = q, R_{-i} = r, W) = ν(o, q) · H(q, r)`. -/
noncomputable def Hf (S : SkewSetup ι O Q T0 V) (i : ι) (q : Q) (r : Rm ι O T0 V i) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : ι → Q => u i = q),
    S.P0 r.1 * (∏ j : { j // j ≠ i }, S.ν (r.2.1 j) (u j)) * S.K r.1 u r.2.2 *
      S.f r.1 r.2.2 / S.pW

omit hW in
theorem Hf_nonneg (hW : 0 < S.pW) (i : ι) (q r) : 0 ≤ S.Hf i q r :=
  Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (S.P0_nonneg _)
    (Finset.prod_nonneg fun _ _ => S.ν_nonneg _ _)) (S.K_nonneg _ _ _)) (S.f_nonneg _ _)) hW.le

omit hW in
theorem lawOQR_eq (i : ι) (o : O) (q : Q) (r : Rm ι O T0 V i) :
    S.lawOQR i ((o, q), r) = S.ν o q * S.Hf i q r := by
  simp only [lawOQR, HolSetup.QTVU, marginal, Hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu : u i = q := (Finset.mem_filter.1 hu).2
  rw [Q_eq, Fz, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [ins_at, hu, ins_ne]
  simp only [ins]
  ring

omit hW in
theorem lawOQ_eq (i : ι) (o : O) (q : Q) :
    S.lawOQ i (o, q) = S.ν o q * ∑ r, S.Hf i q r := by
  simp only [lawOQ, lawOQR_eq, Finset.mul_sum]

omit hW in
theorem lawQ_eq (i : ι) (q : Q) : S.lawQ i q = S.νQ q * ∑ r, S.Hf i q r := by
  simp only [lawQ, lawOQR_eq, ← Finset.mul_sum, νQ, Finset.sum_mul]

/-- BVY `eq:classical-skew-2c` (line 772): given `Qᵢ`, `R_{-i}` is independent of `Ωᵢ` under
`P_{|W}`: `P_{ΩᵢQᵢR_{-i}|W} = P_{ΩᵢQᵢ|W} · P_{R_{-i}|Qᵢ,W}`. -/
theorem lawOQ_mul_condRQ (i : ι) (o : O) (q : Q) (r) :
    S.lawOQ i (o, q) * S.condRQ i q r = S.lawOQR i ((o, q), r) := by
  have hsum : ∑ o', S.lawOQR i ((o', q), r) = S.νQ q * S.Hf i q r := by
    simp only [lawOQR_eq, νQ, Finset.sum_mul]
  rw [condRQ, hsum, lawQ_eq, lawOQ_eq, lawOQR_eq]
  have hH := Hf_nonneg hW i q r
  have hHs : 0 ≤ ∑ r, S.Hf i q r := Finset.sum_nonneg fun r _ => Hf_nonneg hW i q r
  by_cases hQ : S.νQ q = 0
  · have : S.ν o q = 0 := le_antisymm (hQ ▸ S.ν_le_νQ o q) (S.ν_nonneg o q)
    simp [this]
  by_cases hs : ∑ r, S.Hf i q r = 0
  · have : S.Hf i q r = 0 := le_antisymm
      (hs ▸ Finset.single_le_sum (fun r _ => Hf_nonneg hW i q r) (Finset.mem_univ r)) hH
    simp [this, hs]
  · field_simp

/-- The comparison law `P_{Ωᵢ R_{-i}|W} P_{Qᵢ|Ωᵢ}` laid out on `(Ωᵢ × Qᵢ) × R_{-i}`. -/
noncomputable def lawB (S : SkewSetup ι O Q T0 V) (i : ι) (p : (O × Q) × Rm ι O T0 V i) : ℝ :=
  S.hol.QTV (ins i p.1.1 p.2) * S.κ p.1.1 p.1.2

omit hW in
/-- Relabelling `(T, Uᵢ, V) ↔ ((Ωᵢ, Qᵢ), R_{-i})` in `cor:hol`. -/
theorem tvDist_lawOQR_lawB (i : ι) :
    tvDist (S.lawOQR i) (S.lawB i) =
      tvDist (S.hol.QTVU i) (jointOf S.hol.QTV fun p => S.hol.PU i p.1) := by
  rw [← tvDist_comp_equiv (insEquivQ i)]
  congr 1
  funext ⟨⟨o, q⟩, r⟩
  simp only [Function.comp, insEquivQ, Equiv.coe_fn_mk, jointOf, lawB, hol, ins_at]

/-! ### Items 1 and 2 -/

/-! ### Items 1 and 2 -/

omit hW in
theorem sum_νOQ : ∑ p, S.νOQ p = 1 := by
  rw [Fintype.sum_prod_type]; exact S.sum_ν

omit hW in
theorem gW_nonneg (w : ι → O × Q) : 0 ≤ S.gW w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (S.P0_nonneg _) (S.K_nonneg _ _ _)) (S.f_nonneg _ _)

omit hW in
theorem gW_le_one (w : ι → O × Q) : S.gW w ≤ 1 := by
  calc S.gW w ≤ ∑ t0, ∑ v, S.P0 t0 * S.K t0 (fun j => (w j).2) v :=
        Finset.sum_le_sum fun t0 _ => Finset.sum_le_sum fun v _ =>
          mul_le_of_le_one_right (mul_nonneg (S.P0_nonneg _) (S.K_nonneg _ _ _)) (S.f_le_one _ _)
    _ = 1 := by simp only [← Finset.mul_sum, S.sum_K, mul_one, S.sum_P0]

theorem one_le_card_V : (1 : ℝ) ≤ Fintype.card V := by
  obtain ⟨v, -⟩ := HolSetup.Vstar_nonempty hW (H := S.hol)
  exact_mod_cast Fintype.card_pos_iff.2 ⟨v⟩

/-- BVY `lem:classical_skew`, item 1 (line 692):
`𝔼ᵢ ‖P_{ΩᵢXᵢYᵢ|W_C} - P_{ΩᵢXᵢYᵢ}‖ ≤ √δ`. -/
theorem classical_skew_1 [Nonempty ι] :
    (1 / Fintype.card ι) * ∑ i, tvDist (S.lawOQ i) S.νOQ ≤ √S.δ := by
  have hW' : 0 < probW (fun _ : ι => S.νOQ) S.gW := S.probW_eq ▸ hW
  have h41 := holenstein_lemma41_paper (P := fun _ : ι => S.νOQ) (f := S.gW)
    (fun _ p => S.ν_nonneg p.1 p.2) (fun _ => S.sum_νOQ)
    S.gW_nonneg S.gW_le_one hW'
  rw [S.probW_eq] at h41
  simp only [← S.lawOQ_eq_marginal, tvDist_comm _ (S.lawOQ _)] at h41
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hJ := sum_mul_sqrt_le_sqrt_wsum Finset.univ (w := fun _ : ι => 1 / (Fintype.card ι : ℝ))
    (a := fun i => tvDist (S.lawOQ i) S.νOQ ^ 2) (fun _ => by positivity) (fun _ => by positivity)
    (by simp [Finset.card_univ])
  simp only [Real.sqrt_sq (tvDist_nonneg _ _), ← Finset.mul_sum] at hJ
  refine hJ.trans (Real.sqrt_le_sqrt ?_)
  have hV := Real.logb_nonneg one_lt_two (one_le_card_V hW)
  rw [δ]
  gcongr
  linarith

/-- BVY `lem:classical_skew`, item 2 (line 693), on the relabelled space
`(Ωᵢ, Qᵢ) × R_{-i}`: `𝔼ᵢ ‖P_{ΩᵢXᵢYᵢR_{-i}|W_C} - P_{ΩᵢR_{-i}|W_C} P_{XᵢYᵢ|Ωᵢ}‖ ≤ √δ`. -/
theorem classical_skew_2 [Nonempty ι] :
    (1 / Fintype.card ι) * ∑ i, tvDist (S.lawOQR i) (S.lawB i) ≤ √S.δ := by
  simp only [tvDist_lawOQR_lawB]
  refine (HolSetup.holenstein_cor43_paper hW).trans (Real.sqrt_le_sqrt ?_)
  have hc : (0 : ℝ) < S.hol.Vstar.card := by
    exact_mod_cast (HolSetup.Vstar_nonempty hW).card_pos
  have hle : logb 2 (S.hol.Vstar.card : ℝ) ≤ logb 2 (Fintype.card V) :=
    Real.logb_le_logb_of_le one_lt_two hc (by exact_mod_cast Finset.card_le_univ _)
  rw [δ, pW]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-! ### Items 3 and 4 -/

/-- `∑_{o,q} P(Ωᵢ = o | W) P(Qᵢ = q | Ωᵢ = o) ‖P_{R_{-i}|Qᵢ=q,W} - P_{R_{-i}|Ωᵢ=o,W}‖`. -/
noncomputable def skewD (S : SkewSetup ι O Q T0 V) (i : ι) : ℝ :=
  ∑ p : O × Q, S.lawO i p.1 * S.κ p.1 p.2 * tvDist (S.condRQ i p.2) (S.condRO i p.1)

/-- `∑_o P(Ωᵢ = o | W) ‖P_{R_{-i}|Qᵢ=q_⊥,W} - P_{R_{-i}|Ωᵢ=o,W}‖`. -/
noncomputable def skewE (S : SkewSetup ι O Q T0 V) (i : ι) : ℝ :=
  ∑ o, S.lawO i o * tvDist (S.condRQ i S.qbot) (S.condRO i o)

theorem tvDist_lawO_νO (i : ι) : tvDist (S.lawO i) S.νO ≤ tvDist (S.lawOQ i) S.νOQ := by
  rw [lawO_eq_marginalFst hW, νO_eq_marginalFst]
  exact tvDist_marginalFst_le _ _

theorem skewD_le (i : ι) :
    S.skewD i ≤ 2 * tvDist (S.lawOQ i) S.νOQ + tvDist (S.lawOQR i) (S.lawB i) := by
  set X1 := jointOf (jointOf (S.lawO i) S.κ) (fun p => S.condRQ i p.2)
  set X2 := jointOf (S.lawOQ i) (fun p => S.condRQ i p.2)
  set X3 := jointOf (jointOf (S.lawO i) S.κ) (fun p => S.condRO i p.1)
  have h2 : X2 = S.lawOQR i := by
    funext ⟨⟨o, q⟩, r⟩; exact lawOQ_mul_condRQ hW i o q r
  have h3 : X3 = S.lawB i := by
    funext ⟨⟨o, q⟩, r⟩
    simp only [X3, jointOf, lawB]
    rw [mul_right_comm, lawO_mul_condRO hW]
  have hD : S.skewD i = tvDist X1 X3 := by
    rw [tvDist_jointOf_right (jointOf (S.lawO i) S.κ) _ _
      fun p => mul_nonneg (lawO_nonneg hW i _) (S.κ_nonneg _ _)]
    rfl
  have h12 : tvDist X1 X2 ≤ tvDist (jointOf (S.lawO i) S.κ) (S.lawOQ i) :=
    tvDist_jointOf_left_le _ _ _ (fun _ _ => condRQ_nonneg hW i _ _)
      (fun _ => sum_condRQ_le hW i _)
  have hk : tvDist (jointOf (S.lawO i) S.κ) (jointOf S.νO S.κ) ≤ tvDist (S.lawO i) S.νO :=
    tvDist_jointOf_left_le _ _ _ S.κ_nonneg fun o => (S.sum_κ o).le
  have ht := tvDist_triangle (jointOf (S.lawO i) S.κ) (jointOf S.νO S.κ) (S.lawOQ i)
  rw [← S.νOQ_eq, tvDist_comm S.νOQ] at ht
  rw [← S.νOQ_eq] at hk
  rw [h2] at h12
  have h0 := tvDist_lawO_νO hW i
  have h123 := tvDist_triangle X1 X2 X3
  rw [h2, h3] at h123
  rw [hD, h3]
  linarith

theorem skewE_le (i : ι) : S.skewE i ≤ S.skewD i / S.c := by
  rw [le_div_iff₀ S.c_pos, skewE, Finset.sum_mul, skewD, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun o _ => ?_
  have h0 := lawO_nonneg hW i o
  have ht := tvDist_nonneg (S.condRQ i S.qbot) (S.condRO i o)
  calc S.lawO i o * tvDist (S.condRQ i S.qbot) (S.condRO i o) * S.c
      ≤ S.lawO i o * S.κ o S.qbot * tvDist (S.condRQ i S.qbot) (S.condRO i o) := by
        have := S.c_le_κ o
        have : S.lawO i o * S.c ≤ S.lawO i o * S.κ o S.qbot := mul_le_mul_of_nonneg_left this h0
        nlinarith
    _ ≤ ∑ q, S.lawO i o * S.κ o q * tvDist (S.condRQ i q) (S.condRO i o) :=
        Finset.single_le_sum (f := fun q => S.lawO i o * S.κ o q *
          tvDist (S.condRQ i q) (S.condRO i o))
          (fun q _ => mul_nonneg (mul_nonneg h0 (S.κ_nonneg o q)) (tvDist_nonneg _ _))
          (Finset.mem_univ _)

theorem tvDist_condR_le_one (i : ι) (P R : Rm ι O T0 V i → ℝ) (hP0 : ∀ r, 0 ≤ P r)
    (hR0 : ∀ r, 0 ≤ R r) (hP : ∑ r, P r ≤ 1) (hR : ∑ r, R r ≤ 1) : tvDist P R ≤ 1 :=
  tvDist_le_one hP0 hR0 hP hR

/-- The `i`-th term of item 3. -/
theorem skew3_eq (i : ι) :
    tvDist (jointOf (S.lawO i) fun _ => S.condRQ i S.qbot) (jointOf (S.lawO i) (S.condRO i)) =
      S.skewE i :=
  tvDist_jointOf_right _ _ _ (lawO_nonneg hW i)

/-- The `i`-th term of item 4 is at most `E + D + 4 ‖P_{ΩᵢQᵢ|W} - P_{ΩᵢQᵢ}‖`. -/
theorem skew4_le (i : ι) :
    tvDist (jointOf S.νQ fun _ => S.condRQ i S.qbot) (jointOf S.νQ (S.condRQ i)) ≤
      S.skewE i + S.skewD i + 4 * tvDist (S.lawOQ i) S.νOQ := by
  rw [tvDist_jointOf_right S.νQ _ _ fun q => Finset.sum_nonneg fun o _ => S.ν_nonneg o q]
  set y1 : O → ℝ := fun o => tvDist (S.condRQ i S.qbot) (S.condRO i o)
  set y2 : O → ℝ := fun o => ∑ q, S.κ o q * tvDist (S.condRQ i q) (S.condRO i o)
  have hle1 : ∀ R P : Rm ι O T0 V i → ℝ, (∀ r, 0 ≤ P r) → (∀ r, 0 ≤ R r) →
      (∑ r, P r ≤ 1) → (∑ r, R r ≤ 1) → tvDist P R ≤ 1 :=
    fun R P h1 h2 h3 h4 => tvDist_le_one h1 h2 h3 h4
  have hy1 : ∀ o, y1 o ≤ 1 := fun o => hle1 _ _ (condRQ_nonneg hW i _) (condRO_nonneg hW i o)
    (sum_condRQ_le hW i _) (sum_condRO_le hW i o)
  have hy2 : ∀ o, y2 o ≤ 1 := by
    intro o
    calc y2 o ≤ ∑ q, S.κ o q * 1 := Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (hle1 _ _ (condRQ_nonneg hW i _) (condRO_nonneg hW i o)
            (sum_condRQ_le hW i _) (sum_condRO_le hW i o)) (S.κ_nonneg o q)
      _ = 1 := by simp [S.sum_κ]
  have hy1' : ∀ o, 0 ≤ y1 o := fun o => tvDist_nonneg _ _
  have hy2' : ∀ o, 0 ≤ y2 o := fun o =>
    Finset.sum_nonneg fun q _ => mul_nonneg (S.κ_nonneg o q) (tvDist_nonneg _ _)
  have hsplit : ∑ q, S.νQ q * tvDist (S.condRQ i S.qbot) (S.condRQ i q) ≤
      ∑ o, S.νO o * y1 o + ∑ o, S.νO o * y2 o := by
    rw [← Finset.sum_add_distrib]
    simp only [νQ_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun o _ => ?_
    calc ∑ q, S.νO o * S.κ o q * tvDist (S.condRQ i S.qbot) (S.condRQ i q)
        ≤ ∑ q, S.νO o * S.κ o q * (tvDist (S.condRQ i S.qbot) (S.condRO i o) +
            tvDist (S.condRQ i q) (S.condRO i o)) := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (S.νO_nonneg o) (S.κ_nonneg o q))
          have := tvDist_triangle (S.condRQ i S.qbot) (S.condRO i o) (S.condRQ i q)
          rwa [tvDist_comm (S.condRO i o)] at this
      _ = ∑ q, S.νO o * (S.κ o q * tvDist (S.condRQ i S.qbot) (S.condRO i o)) +
            ∑ q, S.νO o * (S.κ o q * tvDist (S.condRQ i q) (S.condRO i o)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = S.νO o * tvDist (S.condRQ i S.qbot) (S.condRO i o) +
            ∑ q, S.νO o * (S.κ o q * tvDist (S.condRQ i q) (S.condRO i o)) := by
          congr 1
          rw [← Finset.mul_sum, ← Finset.sum_mul, S.sum_κ, one_mul]
      _ = S.νO o * y1 o + S.νO o * y2 o := by simp only [y1, y2, Finset.mul_sum]
  have a1 := sum_mul_le_add_tvDist S.νO (S.lawO i) y1 hy1' hy1
  have a2 := sum_mul_le_add_tvDist S.νO (S.lawO i) y2 hy2' hy2
  have e1 : ∑ o, S.lawO i o * y1 o = S.skewE i := rfl
  have e2 : ∑ o, S.lawO i o * y2 o = S.skewD i := by
    simp only [skewD, Fintype.sum_prod_type, y2, Finset.mul_sum, mul_assoc]
  have h0 := tvDist_lawO_νO hW i
  rw [tvDist_comm] at h0
  linarith

theorem avg_skewD_le [Nonempty ι] :
    (1 / Fintype.card ι) * ∑ i, S.skewD i ≤ 3 * √S.δ := by
  have h1 := classical_skew_1 hW
  have h2 := classical_skew_2 hW
  have hm : (0 : ℝ) ≤ 1 / Fintype.card ι := by positivity
  calc (1 / Fintype.card ι) * ∑ i, S.skewD i
      ≤ (1 / Fintype.card ι) * ∑ i, (2 * tvDist (S.lawOQ i) S.νOQ +
          tvDist (S.lawOQR i) (S.lawB i)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => skewD_le hW i) hm
    _ = 2 * ((1 / Fintype.card ι) * ∑ i, tvDist (S.lawOQ i) S.νOQ) +
          (1 / Fintype.card ι) * ∑ i, tvDist (S.lawOQR i) (S.lawB i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ 3 * √S.δ := by linarith

/-- BVY `lem:classical_skew`, item 3 (line 694), with the explicit constant `3 / c`:
`𝔼ᵢ ‖P_{Ωᵢ|W_C} P_{R_{-i}|XᵢYᵢ=(⊥,⊥),W_C} - P_{ΩᵢR_{-i}|W_C}‖ ≤ 3√δ / c`
(the second law written as `P_{Ωᵢ|W_C} P_{R_{-i}|Ωᵢ,W_C}`). -/
theorem classical_skew_3 [Nonempty ι] :
    (1 / Fintype.card ι) * ∑ i, tvDist (jointOf (S.lawO i) fun _ => S.condRQ i S.qbot)
      (jointOf (S.lawO i) (S.condRO i)) ≤ 3 * √S.δ / S.c := by
  simp only [skew3_eq hW]
  have hm : (0 : ℝ) ≤ 1 / Fintype.card ι := by positivity
  calc (1 / Fintype.card ι) * ∑ i, S.skewE i ≤ (1 / Fintype.card ι) * ∑ i, S.skewD i / S.c :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => skewE_le hW i) hm
    _ = ((1 / Fintype.card ι) * ∑ i, S.skewD i) / S.c := by rw [← Finset.sum_div, mul_div_assoc]
    _ ≤ 3 * √S.δ / S.c := div_le_div_of_nonneg_right (avg_skewD_le hW) S.c_pos.le

/-- BVY `lem:classical_skew`, item 4 (line 695), with the explicit constant `3 / c + 7`:
`𝔼ᵢ ‖P_{XᵢYᵢ} P_{R_{-i}|XᵢYᵢ=(⊥,⊥),W_C} - P_{XᵢYᵢ} P_{R_{-i}|XᵢYᵢ,W_C}‖ ≤ (3/c + 7)√δ`. -/
theorem classical_skew_4 [Nonempty ι] :
    (1 / Fintype.card ι) * ∑ i, tvDist (jointOf S.νQ fun _ => S.condRQ i S.qbot)
      (jointOf S.νQ (S.condRQ i)) ≤ (3 / S.c + 7) * √S.δ := by
  have hm : (0 : ℝ) ≤ 1 / Fintype.card ι := by positivity
  have h1 := classical_skew_1 hW
  have hD := avg_skewD_le hW
  have hE : (1 / Fintype.card ι) * ∑ i, S.skewE i ≤ 3 * √S.δ / S.c := by
    have := classical_skew_3 hW
    simp only [skew3_eq hW] at this
    exact this
  calc (1 / Fintype.card ι) * ∑ i, tvDist (jointOf S.νQ fun _ => S.condRQ i S.qbot)
        (jointOf S.νQ (S.condRQ i))
      ≤ (1 / Fintype.card ι) * ∑ i, (S.skewE i + S.skewD i +
          4 * tvDist (S.lawOQ i) S.νOQ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => skew4_le hW i) hm
    _ = (1 / Fintype.card ι) * ∑ i, S.skewE i + (1 / Fintype.card ι) * ∑ i, S.skewD i +
          4 * ((1 / Fintype.card ι) * ∑ i, tvDist (S.lawOQ i) S.νOQ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ 3 * √S.δ / S.c + 3 * √S.δ + 4 * √S.δ := by linarith
    _ = (3 / S.c + 7) * √S.δ := by ring

end SkewSetup

end Skew

end MIPStar
