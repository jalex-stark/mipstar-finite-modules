import LeanMipstar.ParRep.KL

/-!
# Holenstein's Lemma 4.1 and Corollary 4.3

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`), `lem:hol` (line 703) and `cor:hol` (line 711),
restated from Holenstein (2009). Both are proved here, in a slightly stronger form (natural log
and an extra factor `1/2` from Pinsker), and then in the paper's form (base-2 log, no `1/2`).

**Modelling the event `W`.** In both statements the event `W` may live on a larger probability
space than the variables shown (in BVY it involves the answers `A_C, B_C`). All that matters is the
conditional probability `f = P(W | ·)` of `W` given the displayed variables, a function with
values in `[0, 1]`; then `P(W) = 𝔼 f` and `P_{· | W} = P · f / P(W)` (Bayes). We therefore state
both results for an arbitrary `f` with `0 ≤ f ≤ 1`; an event `W` on the displayed variables
themselves is the special case of an indicator `f`.

**`cor:hol`.** The paper writes `P_{TUV} = P_T · P_{U₁|T} ⋯ P_{U_m} · P_{V|TU}`; we read the last
factor of the product as `P_{U_m | T}` (a typo: Holenstein's statement has all `U_i` conditioned
on `T`). The distribution `P_{T Uᵢ V | W}` is laid out on `(T × V) × Uᵢ`.
-/

open Real

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  [∀ i, DecidableEq (U i)]

/-- `log y ≤ log₂ y` for `y ≥ 1`: the natural-log bounds imply the paper's base-2 bounds. -/
theorem log_le_logb_two {y : ℝ} (hy : 1 ≤ y) : log y ≤ logb 2 y := by
  have h0 : 0 ≤ log y := Real.log_nonneg hy
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h2' : log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [Real.logb, le_div_iff₀ h2]
  nlinarith

/-! ### Lemma 4.1 -/

section Lemma41

variable {P : ∀ i, U i → ℝ} {f : (∀ i, U i) → ℝ}

/-- `P(W) = ∑_u (∏ᵢ Pᵢ(uᵢ)) f(u)` for a product measure and `f = P(W | U = ·)`. -/
noncomputable def probW (P : ∀ i, U i → ℝ) (f : (∀ i, U i) → ℝ) : ℝ :=
  ∑ u, prodDist P u * f u

/-- The conditional distribution `P_{U | W}(u) = P_U(u) f(u) / P(W)`. -/
noncomputable def condW (P : ∀ i, U i → ℝ) (f : (∀ i, U i) → ℝ) (u : ∀ i, U i) : ℝ :=
  prodDist P u * f u / probW P f

/-- BVY `lem:hol` (line 703), Holenstein's Lemma 4.1, strong form: for a product distribution
`P_U = ∏ᵢ P_{Uᵢ}` and an event `W` with `P(W | U = u) = f u`,
`∑ᵢ ‖P_{Uᵢ} - P_{Uᵢ | W}‖² ≤ ln (1 / P(W)) / 2`. -/
theorem holenstein_lemma41 (hP0 : ∀ i v, 0 ≤ P i v) (hP1 : ∀ i, ∑ v, P i v = 1)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) (hW : 0 < probW P f) :
    ∑ i, tvDist (P i) (marginal (condW P f) i) ^ 2 ≤ log (1 / probW P f) / 2 := by
  set pW := probW P f
  have hQ0 : ∀ u, 0 ≤ condW P f u := fun u =>
    div_nonneg (mul_nonneg (prodDist_nonneg hP0 u) (hf0 u)) hW.le
  have hQ1 : ∑ u, condW P f u = 1 := by
    simp only [condW, ← Finset.sum_div]; exact div_self hW.ne'
  have hprod : ∀ u, condW P f u ≠ 0 → prodDist P u ≠ 0 := by
    intro u hu h; apply hu; simp [condW, h]
  have hac : ∀ u, condW P f u ≠ 0 → ∀ i, P i (u i) ≠ 0 := fun u hu i h =>
    hprod u hu (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hpin : ∀ i, tvDist (P i) (marginal (condW P f) i) ^ 2 ≤
      klDiv (marginal (condW P f) i) (P i) / 2 := by
    intro i
    rw [tvDist_comm]
    refine tvDist_sq_le_klDiv (marginal_nonneg hQ0 i) (hP0 i)
      ((sum_marginal _ i).trans hQ1) (hP1 i) fun v hv => ?_
    refine Finset.sum_eq_zero fun u hu => ?_
    by_contra h
    exact hac u h i ((Finset.mem_filter.1 hu).2 ▸ hv)
  have hkl : klDiv (condW P f) (prodDist P) ≤ log (1 / pW) := by
    refine klDiv_le_log_of_le hQ0 hQ1 (prodDist_nonneg hP0) fun u _ => ?_
    rw [condW, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (prodDist_nonneg hP0 u) (hf1 u)) hW.le
  calc ∑ i, tvDist (P i) (marginal (condW P f) i) ^ 2
      ≤ ∑ i, klDiv (marginal (condW P f) i) (P i) / 2 := Finset.sum_le_sum fun i _ => hpin i
    _ = (∑ i, klDiv (marginal (condW P f) i) (P i)) / 2 := by rw [Finset.sum_div]
    _ ≤ klDiv (condW P f) (prodDist P) / 2 := by
        gcongr; exact sum_klDiv_marginal_le hQ0 hQ1 P hac
    _ ≤ log (1 / pW) / 2 := by gcongr

theorem probW_le_one (hP0 : ∀ i v, 0 ≤ P i v) (hP1 : ∀ i, ∑ v, P i v = 1)
    (hf1 : ∀ u, f u ≤ 1) : probW P f ≤ 1 := by
  calc probW P f ≤ ∑ u, prodDist P u :=
        Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (prodDist_nonneg hP0 u) (hf1 u)
    _ = 1 := sum_prodDist hP1

/-- BVY `lem:hol` (line 703) in the paper's form: `∑ᵢ ‖P_{Uᵢ} - P_{Uᵢ | W}‖² ≤ log₂ (1 / P(W))`.
-/
theorem holenstein_lemma41_paper (hP0 : ∀ i v, 0 ≤ P i v) (hP1 : ∀ i, ∑ v, P i v = 1)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1) (hW : 0 < probW P f) :
    ∑ i, tvDist (P i) (marginal (condW P f) i) ^ 2 ≤ logb 2 (1 / probW P f) := by
  have hy : 1 ≤ 1 / probW P f := by
    rw [le_div_iff₀ hW, one_mul]; exact probW_le_one hP0 hP1 hf1
  have := holenstein_lemma41 hP0 hP1 hf0 hf1 hW
  have h0 := Real.log_nonneg hy
  linarith [log_le_logb_two hy]

end Lemma41

/-! ### Corollary 4.3 -/

section Cor43

variable {T V : Type*} [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq V]

/-- The data of `cor:hol`: `P_{TUV} = P_T · ∏ᵢ P_{Uᵢ|T} · P_{V|TU}` and `f = P(W | T, U, V)`. -/
structure HolSetup (ι : Type*) [Fintype ι] (U : ι → Type*) [∀ i, Fintype (U i)]
    (T V : Type*) [Fintype T] [Fintype V] where
  /-- `P_T`. -/
  PT : T → ℝ
  /-- `P_{Uᵢ | T}`. -/
  PU : ∀ i, T → U i → ℝ
  /-- `P_{V | T U}`. -/
  PV : T → (∀ i, U i) → V → ℝ
  /-- `P(W | T, U, V)`. -/
  f : T → (∀ i, U i) → V → ℝ
  PT_nonneg : ∀ t, 0 ≤ PT t
  sum_PT : ∑ t, PT t = 1
  PU_nonneg : ∀ i t v, 0 ≤ PU i t v
  sum_PU : ∀ i t, ∑ v, PU i t v = 1
  PV_nonneg : ∀ t u v, 0 ≤ PV t u v
  sum_PV : ∀ t u, ∑ v, PV t u v = 1
  f_nonneg : ∀ t u v, 0 ≤ f t u v
  f_le_one : ∀ t u v, f t u v ≤ 1

namespace HolSetup

variable (H : HolSetup ι U T V)

/-- The joint law `P(t, u, v)`. -/
noncomputable def joint (t : T) (u : ∀ i, U i) (v : V) : ℝ :=
  H.PT t * prodDist (fun i => H.PU i t) u * H.PV t u v

/-- `P(W)`. -/
noncomputable def pW : ℝ := ∑ t, ∑ u, ∑ v, H.joint t u v * H.f t u v

/-- `P_{TUV | W}`. -/
noncomputable def Q (t : T) (u : ∀ i, U i) (v : V) : ℝ := H.joint t u v * H.f t u v / H.pW

/-- `P_{TV | W}` on `T × V`. -/
noncomputable def QTV (p : T × V) : ℝ := ∑ u, H.Q p.1 u p.2

/-- `P_{T Uᵢ V | W}`, laid out on `(T × V) × Uᵢ`. -/
noncomputable def QTVU (i : ι) (q : (T × V) × U i) : ℝ :=
  marginal (fun u => H.Q q.1.1 u q.1.2) i q.2

/-- `𝒱* = {v : P_{V | W}(v) > 0}`. -/
noncomputable def Vstar : Finset V := Finset.univ.filter fun v => ∑ t, H.QTV (t, v) ≠ 0

/-- The conditional `P_{U | T = t, V = v, W}`. -/
noncomputable def cU (p : T × V) (u : ∀ i, U i) : ℝ := H.Q p.1 u p.2 / H.QTV p

variable {H}

theorem joint_nonneg (t u v) : 0 ≤ H.joint t u v :=
  mul_nonneg (mul_nonneg (H.PT_nonneg t) (prodDist_nonneg (fun i => H.PU_nonneg i t) u))
    (H.PV_nonneg t u v)

theorem PV_le_one (t u v) : H.PV t u v ≤ 1 :=
  (H.sum_PV t u) ▸ Finset.single_le_sum (fun w _ => H.PV_nonneg t u w) (Finset.mem_univ v)

variable (hW : 0 < H.pW)
include hW

theorem Q_nonneg (t u v) : 0 ≤ H.Q t u v :=
  div_nonneg (mul_nonneg (joint_nonneg t u v) (H.f_nonneg t u v)) hW.le

theorem sum_Q : ∑ t, ∑ u, ∑ v, H.Q t u v = 1 := by
  simp only [Q, ← Finset.sum_div]; exact div_self hW.ne'

theorem QTV_nonneg (p : T × V) : 0 ≤ H.QTV p := Finset.sum_nonneg fun _ _ => Q_nonneg hW _ _ _

theorem sum_QTV : ∑ p, H.QTV p = 1 := by
  rw [← sum_Q hW, Fintype.sum_prod_type]
  simp only [QTV]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_comm

theorem Q_le_QTV (t u v) : H.Q t u v ≤ H.QTV (t, v) :=
  Finset.single_le_sum (fun w _ => Q_nonneg hW t w v) (Finset.mem_univ u)

theorem Q_eq_zero_of_QTV {t v} (h : H.QTV (t, v) = 0) (u) : H.Q t u v = 0 :=
  le_antisymm (h ▸ Q_le_QTV hW t u v) (Q_nonneg hW t u v)

theorem PU_ne_zero {t u v} (h : H.Q t u v ≠ 0) (i : ι) : H.PU i t (u i) ≠ 0 := by
  intro h0; apply h
  simp only [Q, joint, prodDist]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]
  simp

theorem PT_ne_zero {t u v} (h : H.Q t u v ≠ 0) : H.PT t ≠ 0 := by
  intro h0; apply h; simp [Q, joint, h0]

/-- `P_{T Uᵢ V | W} = P_{TV | W} · P_{Uᵢ | T, V, W}`. -/
theorem QTVU_eq (i : ι) : H.QTVU i = jointOf H.QTV (fun p => marginal (H.cU p) i) := by
  funext ⟨p, w⟩
  simp only [QTVU, jointOf, marginal, cU, ← Finset.sum_div]
  by_cases hp : H.QTV p = 0
  · rw [hp, zero_mul]
    exact Finset.sum_eq_zero fun u _ => Q_eq_zero_of_QTV hW hp u
  · rw [mul_div_cancel₀ _ hp]

theorem cU_nonneg (p : T × V) (u) : 0 ≤ H.cU p u := div_nonneg (Q_nonneg hW _ _ _) (QTV_nonneg hW p)

theorem sum_cU {p : T × V} (hp : H.QTV p ≠ 0) : ∑ u, H.cU p u = 1 := by
  simp only [cU, ← Finset.sum_div]; exact div_self hp

/-- Per `(t, v)`: `∑ᵢ ‖P_{Uᵢ|t,v,W} - P_{Uᵢ|t}‖² ≤ D(P_{U|t,v,W} ‖ P_{U|t}) / 2`. -/
theorem sum_tv_sq_le {p : T × V} (hp : H.QTV p ≠ 0) :
    ∑ i, tvDist (marginal (H.cU p) i) (H.PU i p.1) ^ 2 ≤
      klDiv (H.cU p) (prodDist fun i => H.PU i p.1) / 2 := by
  have hac : ∀ u, H.cU p u ≠ 0 → ∀ i, H.PU i p.1 (u i) ≠ 0 := by
    intro u hu i
    refine PU_ne_zero hW (t := p.1) (v := p.2) ?_ i
    intro h; apply hu; simp [cU, h]
  have hpin : ∀ i, tvDist (marginal (H.cU p) i) (H.PU i p.1) ^ 2 ≤
      klDiv (marginal (H.cU p) i) (H.PU i p.1) / 2 := by
    intro i
    refine tvDist_sq_le_klDiv (marginal_nonneg (cU_nonneg hW p) i) (H.PU_nonneg i p.1)
      ((sum_marginal _ i).trans (sum_cU hW hp)) (H.sum_PU i p.1) fun w hw => ?_
    refine Finset.sum_eq_zero fun u hu => ?_
    by_contra h
    exact hac u h i ((Finset.mem_filter.1 hu).2 ▸ hw)
  calc ∑ i, tvDist (marginal (H.cU p) i) (H.PU i p.1) ^ 2
      ≤ ∑ i, klDiv (marginal (H.cU p) i) (H.PU i p.1) / 2 := Finset.sum_le_sum fun i _ => hpin i
    _ = (∑ i, klDiv (marginal (H.cU p) i) (H.PU i p.1)) / 2 := by rw [Finset.sum_div]
    _ ≤ _ := by
        gcongr; exact sum_klDiv_marginal_le (cU_nonneg hW p) (sum_cU hW hp) _ hac

/-- `QTV p · D(P_{U|p,W} ‖ P_{U|t}) ≤ QTV p · log (P_T(t) / (P(W) QTV p))`. -/
theorem QTV_mul_klDiv_le (p : T × V) :
    H.QTV p * klDiv (H.cU p) (prodDist fun i => H.PU i p.1) ≤
      H.QTV p * log (H.PT p.1 / (H.pW * H.QTV p)) := by
  by_cases hp : H.QTV p = 0
  · simp [hp]
  have hpp : 0 < H.QTV p := lt_of_le_of_ne (QTV_nonneg hW p) (Ne.symm hp)
  apply mul_le_mul_of_nonneg_left _ hpp.le
  refine klDiv_le_log_of_le (cU_nonneg hW p) (sum_cU hW hp)
    (prodDist_nonneg fun i => H.PU_nonneg i p.1) fun u _ => ?_
  have hR := prodDist_nonneg (fun i => H.PU_nonneg i p.1) u
  have hT := H.PT_nonneg p.1
  rw [cU, Q, joint, div_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hW hpp).le
  have h1 : H.PV p.1 u p.2 * H.f p.1 u p.2 ≤ 1 :=
    mul_le_one₀ (PV_le_one _ _ _) (H.f_nonneg _ _ _) (H.f_le_one _ _ _)
  calc H.PT p.1 * prodDist (fun i => H.PU i p.1) u * H.PV p.1 u p.2 * H.f p.1 u p.2
      = (H.PT p.1 * prodDist (fun i => H.PU i p.1) u) * (H.PV p.1 u p.2 * H.f p.1 u p.2) := by
        ring
    _ ≤ H.PT p.1 * prodDist (fun i => H.PU i p.1) u * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hT hR)
    _ = _ := by ring

theorem Vstar_nonempty : H.Vstar.Nonempty := by
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [sum_QTV hW]; exact one_ne_zero : ∑ p, H.QTV p ≠ 0)
  refine ⟨p.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  have h1 := Finset.single_le_sum (fun t _ => QTV_nonneg hW (t, p.2)) (Finset.mem_univ p.1)
  have h2 := lt_of_le_of_ne (QTV_nonneg hW p) (Ne.symm hp)
  exact (lt_of_lt_of_le h2 h1).ne'

/-- `∑_{t,v} P_{TV|W}(t,v) log (P_T(t) / P_{TV|W}(t,v)) ≤ log |𝒱*|` (Gibbs). -/
theorem sum_QTV_log_le :
    ∑ p, H.QTV p * log (H.PT p.1 / H.QTV p) ≤ log H.Vstar.card := by
  have hc : (0 : ℝ) < H.Vstar.card := by exact_mod_cast (Vstar_nonempty hW).card_pos
  set S : T × V → ℝ := fun p =>
    H.PT p.1 * (if p.2 ∈ H.Vstar then (1 : ℝ) / (H.Vstar.card : ℝ) else 0)
  have hS0 : ∀ p, 0 ≤ S p := fun p => mul_nonneg (H.PT_nonneg _) (by split_ifs <;> positivity)
  have hSsum : ∑ p, S p = 1 := by
    have hv : ∑ v, (if v ∈ H.Vstar then (1 : ℝ) / (H.Vstar.card : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
    simp only [S, Fintype.sum_prod_type, ← Finset.mul_sum, hv, mul_one, H.sum_PT]
  have hsupp : ∀ p, H.QTV p ≠ 0 → H.PT p.1 ≠ 0 ∧ p.2 ∈ H.Vstar := by
    intro p hp
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    refine ⟨PT_ne_zero hW hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => hp ?_⟩⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => QTV_nonneg hW (t, p.2)).1 h0 p.1
      (Finset.mem_univ _)
    exact this
  have hac : AbsCont H.QTV S := by
    intro p hp
    by_contra h
    obtain ⟨h1, h2⟩ := hsupp p h
    simp only [S, h2, if_true] at hp
    exact (mul_ne_zero h1 (one_div_pos.2 hc).ne') hp
  have hg := sum_mul_log_div_le (QTV_nonneg hW) hS0 hac
  rw [hSsum, sum_QTV hW, sub_self] at hg
  have hterm : ∀ p, H.QTV p * log (S p / H.QTV p) =
      H.QTV p * log (H.PT p.1 / H.QTV p) - H.QTV p * log H.Vstar.card := by
    intro p
    by_cases hp : H.QTV p = 0
    · simp [hp]
    obtain ⟨h1, h2⟩ := hsupp p hp
    simp only [S, h2, if_true]
    rw [← mul_sub, show H.PT p.1 * (1 / (H.Vstar.card : ℝ)) / H.QTV p =
      H.PT p.1 / H.QTV p / H.Vstar.card by ring, Real.log_div (div_ne_zero h1 hp) hc.ne']
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_QTV hW, one_mul] at hg
  linarith

/-- `∑_{t,v} P_{TV|W} D(P_{U|t,v,W} ‖ P_{U|t}) ≤ log |𝒱*| + log (1 / P(W))`. -/
theorem sum_QTV_mul_klDiv_le :
    ∑ p, H.QTV p * klDiv (H.cU p) (prodDist fun i => H.PU i p.1) ≤
      log H.Vstar.card + log (1 / H.pW) := by
  refine (Finset.sum_le_sum fun p _ => QTV_mul_klDiv_le hW p).trans ?_
  have hsplit : ∀ p, H.QTV p * log (H.PT p.1 / (H.pW * H.QTV p)) =
      H.QTV p * log (H.PT p.1 / H.QTV p) + H.QTV p * log (1 / H.pW) := by
    intro p
    by_cases hp : H.QTV p = 0
    · simp [hp]
    have hT : H.PT p.1 ≠ 0 := by
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      exact PT_ne_zero hW hu
    rw [← mul_add, ← Real.log_mul (div_ne_zero hT hp) (one_div_ne_zero hW.ne')]
    congr 2
    field_simp
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, sum_QTV hW, one_mul]
  linarith [sum_QTV_log_le hW]

/-- BVY `cor:hol` (line 711), Holenstein's Corollary 4.3, strong form (natural log, factor `1/2`):
`(1/m) ∑ᵢ ‖P_{T Uᵢ V | W} - P_{TV|W} P_{Uᵢ|T}‖ ≤ √((1/m)(ln |𝒱*| + ln (1/P(W))) / 2)`. -/
theorem holenstein_cor43 [Nonempty ι] :
    (1 / Fintype.card ι) * ∑ i, tvDist (H.QTVU i) (jointOf H.QTV fun p => H.PU i p.1) ≤
      √((1 / Fintype.card ι) * (log H.Vstar.card + log (1 / H.pW)) / 2) := by
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm : 0 < m := by simp only [m]; exact_mod_cast Fintype.card_pos
  set tv : ι → T × V → ℝ := fun i p => tvDist (marginal (H.cU p) i) (H.PU i p.1)
  have htv0 : ∀ i p, 0 ≤ tv i p := fun i p => tvDist_nonneg _ _
  have hrw : ∀ i, tvDist (H.QTVU i) (jointOf H.QTV fun p => H.PU i p.1) =
      ∑ p, H.QTV p * tv i p := by
    intro i; rw [QTVU_eq hW i]; exact tvDist_jointOf_right _ _ _ (QTV_nonneg hW)
  simp only [hrw]
  rw [Finset.sum_comm, Finset.mul_sum]
  -- Jensen over `i` for each `p`
  have hJ1 : ∀ p, 1 / m * ∑ i, H.QTV p * tv i p ≤
      H.QTV p * √(∑ i, 1 / m * tv i p ^ 2) := by
    intro p
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / m), mul_assoc, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (QTV_nonneg hW p)
    have := sum_mul_sqrt_le_sqrt_wsum Finset.univ (w := fun _ => 1 / m) (a := fun i => tv i p ^ 2)
      (fun _ => by positivity) (fun _ => sq_nonneg _)
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; rfl)
    simpa only [Real.sqrt_sq (htv0 _ p)] using this
  refine (Finset.sum_le_sum fun p _ => hJ1 p).trans ?_
  -- Jensen over `p`
  have hJ2 := sum_mul_sqrt_le_sqrt_wsum Finset.univ (w := H.QTV)
    (a := fun p => ∑ i, 1 / m * tv i p ^ 2) (QTV_nonneg hW) (fun p => Finset.sum_nonneg fun i _ => by positivity) (sum_QTV hW).le
  refine hJ2.trans (Real.sqrt_le_sqrt ?_)
  have hp : ∀ p, H.QTV p * ∑ i, 1 / m * tv i p ^ 2 ≤
      1 / m * (H.QTV p * klDiv (H.cU p) (prodDist fun i => H.PU i p.1)) / 2 := by
    intro p
    rw [← Finset.mul_sum]
    by_cases hp : H.QTV p = 0
    · simp [hp]
    have := sum_tv_sq_le hW hp
    have hq := QTV_nonneg hW p
    have : H.QTV p * (1 / m * ∑ i, tv i p ^ 2) ≤
        H.QTV p * (1 / m * (klDiv (H.cU p) (prodDist fun i => H.PU i p.1) / 2)) := by
      gcongr
    linarith
  calc ∑ p, H.QTV p * ∑ i, 1 / m * tv i p ^ 2
      ≤ ∑ p, 1 / m * (H.QTV p * klDiv (H.cU p) (prodDist fun i => H.PU i p.1)) / 2 :=
        Finset.sum_le_sum fun p _ => hp p
    _ = 1 / m * (∑ p, H.QTV p * klDiv (H.cU p) (prodDist fun i => H.PU i p.1)) / 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ 1 / m * (log H.Vstar.card + log (1 / H.pW)) / 2 := by
        gcongr; exact sum_QTV_mul_klDiv_le hW

theorem pW_le_one : H.pW ≤ 1 := by
  calc H.pW ≤ ∑ t, ∑ u, ∑ v, H.joint t u v :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          mul_le_of_le_one_right (joint_nonneg t u v) (H.f_le_one t u v)
    _ = ∑ t, H.PT t * ∑ u, prodDist (fun i => H.PU i t) u := by
        simp only [joint, ← Finset.mul_sum, H.sum_PV, mul_one]
    _ = 1 := by simp only [sum_prodDist (H.sum_PU · _), mul_one, H.sum_PT]

/-- BVY `cor:hol` (line 711) in the paper's form (base-2 logarithm):
`(1/m) ∑ᵢ ‖P_{T Uᵢ V | W} - P_{TV|W} P_{Uᵢ|T}‖ ≤ √((1/m)(log₂ |𝒱*| + log₂ (1/P(W))))`. -/
theorem holenstein_cor43_paper [Nonempty ι] :
    (1 / Fintype.card ι) * ∑ i, tvDist (H.QTVU i) (jointOf H.QTV fun p => H.PU i p.1) ≤
      √((1 / Fintype.card ι) * (logb 2 H.Vstar.card + logb 2 (1 / H.pW))) := by
  refine (holenstein_cor43 hW).trans (Real.sqrt_le_sqrt ?_)
  have hc : (1 : ℝ) ≤ H.Vstar.card := by exact_mod_cast (Vstar_nonempty hW).card_pos
  have hy : 1 ≤ 1 / H.pW := by rw [le_div_iff₀ hW, one_mul]; exact pW_le_one hW
  have h1 := log_le_logb_two hc
  have h2 := log_le_logb_two hy
  have h3 := Real.log_nonneg hc
  have h4 := Real.log_nonneg hy
  have hm : (0 : ℝ) ≤ 1 / Fintype.card ι := by positivity
  have : 1 / (Fintype.card ι : ℝ) * (log H.Vstar.card + log (1 / H.pW)) ≤
      1 / Fintype.card ι * (logb 2 H.Vstar.card + logb 2 (1 / H.pW)) := by gcongr
  have : 0 ≤ 1 / (Fintype.card ι : ℝ) * (log H.Vstar.card + log (1 / H.pW)) := by positivity
  linarith

end HolSetup

end Cor43

end MIPStar
