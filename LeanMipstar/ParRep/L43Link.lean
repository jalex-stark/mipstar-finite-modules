import LeanMipstar.ParRep.Section4Basic

/-!
# BVY lem:norms-are-close, the link (line 1404)

Rewrites `Hf i q r` of the real skew setup as `c_r · γ_{r,q}²` (BVY `lem:norms-are-close`,
first display of the proof).
-/

set_option linter.unusedSectionVars false

namespace MIPStar
namespace BVY4
namespace L43

open Finset SkewReal GammaReal Skew.SkewSetup

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))

theorem l43_oFull_in {i : COut C} (r : RR C X Y A B i) (k : Fin n) (hk : k ∈ C) :
    oFull x₀ C r k = Sum.inr (r.1 ⟨k, hk⟩) := by
  simp only [oFull, oOf, glue_of_mem C _ _ hk]

theorem l43_oFull_out {i : COut C} (r : RR C X Y A B i) (k : COut C) (hk : k ≠ i) :
    oFull x₀ C r k.1 = Sum.inl (r.2.1 ⟨k, hk⟩) := by
  simp only [oFull, oOf, glue_of_not_mem C _ _ k.2]
  rw [ins_ne i _ r ⟨k, hk⟩]

/-- `uF` vanishes off the tuples that agree with `t = r.1` on `C`. -/
theorem l43_uF_eq_zero {i : COut C} (r : RR C X Y A B i) (φ : X → ℝ) (x : Fin n → X)
    (k : Fin n) (hk : k ∈ C) (hx : x k ≠ (r.1 ⟨k, hk⟩).1) :
    uF G α x₀ i.1 (oFull x₀ C r) φ x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have hki : k ≠ i.1 := fun h => i.2 (h ▸ hk)
  rw [if_neg hki, aW, l43_oFull_in x₀ C r k hk]
  simp [hx]

theorem l43_wF_eq_zero {i : COut C} (r : RR C X Y A B i) (φ : Y → ℝ) (y : Fin n → Y)
    (k : Fin n) (hk : k ∈ C) (hy : y k ≠ (r.1 ⟨k, hk⟩).2) :
    wF G α y₀ i.1 (oFull x₀ C r) φ y = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have hki : k ≠ i.1 := fun h => i.2 (h ▸ hk)
  rw [if_neg hki, bW, l43_oFull_in x₀ C r k hk]
  simp [hy]


/-- `uF` on the tuple glued from `t = r.1` and `u` off `C`. -/
theorem l43_uF_glue {i : COut C} (r : RR C X Y A B i) (φ : X → ℝ) (ux : COut C → X) :
    uF G α x₀ i.1 (oFull x₀ C r) φ (glue C (fun k => (r.1 k).1) ux) =
      φ (ux i) * ∏ k : {k // k ≠ i}, G.pXgivenDM α x₀ (r.2.1 k) (ux k) := by
  rw [uF, prod_split C]
  have hin : ∏ k : CIn C, (if k.1 = i.1 then φ (glue C (fun k => (r.1 k).1) ux k.1) else
      aW G α x₀ (oFull x₀ C r) k.1 (glue C (fun k => (r.1 k).1) ux k.1)) = 1 := by
    refine Finset.prod_eq_one fun k _ => ?_
    have hki : k.1 ≠ i.1 := fun h => i.2 (h ▸ k.2)
    rw [if_neg hki, aW, l43_oFull_in x₀ C r k.1 k.2, glue_of_mem C _ _ k.2]
    simp
  rw [hin, one_mul, Fintype.prod_eq_mul_prod_subtype_ne _ i, if_pos rfl,
    glue_of_not_mem C _ _ i.2]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hki : k.1.1 ≠ i.1 := fun h => k.2 (Subtype.ext h)
  rw [if_neg hki, aW, l43_oFull_out x₀ C r k.1 k.2, glue_of_not_mem C _ _ k.1.2]

theorem l43_wF_glue {i : COut C} (r : RR C X Y A B i) (φ : Y → ℝ) (uy : COut C → Y) :
    wF G α y₀ i.1 (oFull x₀ C r) φ (glue C (fun k => (r.1 k).2) uy) =
      φ (uy i) * ∏ k : {k // k ≠ i}, G.pYgivenDM α y₀ (r.2.1 k) (uy k) := by
  rw [wF, prod_split C]
  have hin : ∏ k : CIn C, (if k.1 = i.1 then φ (glue C (fun k => (r.1 k).2) uy k.1) else
      bW G α y₀ (oFull x₀ C r) k.1 (glue C (fun k => (r.1 k).2) uy k.1)) = 1 := by
    refine Finset.prod_eq_one fun k _ => ?_
    have hki : k.1 ≠ i.1 := fun h => i.2 (h ▸ k.2)
    rw [if_neg hki, bW, l43_oFull_in x₀ C r k.1 k.2, glue_of_mem C _ _ k.2]
    simp
  rw [hin, one_mul, Fintype.prod_eq_mul_prod_subtype_ne _ i, if_pos rfl,
    glue_of_not_mem C _ _ i.2]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hki : k.1.1 ≠ i.1 := fun h => k.2 (Subtype.ext h)
  rw [if_neg hki, bW, l43_oFull_out x₀ C r k.1 k.2, glue_of_not_mem C _ _ k.1.2]

/-- Summing against `uF` only sees tuples agreeing with `t = r.1` on `C`. -/
theorem l43_sum_uF {i : COut C} (r : RR C X Y A B i) (φ : X → ℝ) (Φ : (Fin n → X) → ℝ) :
    ∑ x, uF G α x₀ i.1 (oFull x₀ C r) φ x * Φ x =
      ∑ ux : COut C → X, uF G α x₀ i.1 (oFull x₀ C r) φ (glue C (fun k => (r.1 k).1) ux) *
        Φ (glue C (fun k => (r.1 k).1) ux) := by
  rw [sum_glue C]
  refine Finset.sum_eq_single _ (fun tx _ htx => ?_) (fun h => (h (Finset.mem_univ _)).elim)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 htx
  refine Finset.sum_eq_zero fun ux _ => ?_
  rw [l43_uF_eq_zero G α x₀ C r φ _ k.1 k.2 (by rw [glue_of_mem C _ _ k.2]; exact hk), zero_mul]

theorem l43_sum_wF {i : COut C} (r : RR C X Y A B i) (φ : Y → ℝ) (Φ : (Fin n → Y) → ℝ) :
    ∑ y, wF G α y₀ i.1 (oFull x₀ C r) φ y * Φ y =
      ∑ uy : COut C → Y, wF G α y₀ i.1 (oFull x₀ C r) φ (glue C (fun k => (r.1 k).2) uy) *
        Φ (glue C (fun k => (r.1 k).2) uy) := by
  rw [sum_glue C]
  refine Finset.sum_eq_single _ (fun ty _ hty => ?_) (fun h => (h (Finset.mem_univ _)).elim)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hty
  refine Finset.sum_eq_zero fun uy _ => ?_
  rw [l43_wF_eq_zero G α x₀ y₀ C r φ _ k.1 k.2 (by rw [glue_of_mem C _ _ k.2]; exact hk),
    zero_mul]

theorem l43_glue_qx (t : CIn C → X × Y) (u : COut C → X × Y) :
    glue C (fun k => (t k).1) (fun k => (u k).1) = qx C t u := by
  funext k
  by_cases hk : k ∈ C
  · rw [qx, glue_of_mem C _ _ hk, glue_of_mem C _ _ hk]
  · rw [qx, glue_of_not_mem C _ _ hk, glue_of_not_mem C _ _ hk]

theorem l43_glue_qy (t : CIn C → X × Y) (u : COut C → X × Y) :
    glue C (fun k => (t k).2) (fun k => (u k).2) = qy C t u := by
  funext k
  by_cases hk : k ∈ C
  · rw [qy, glue_of_mem C _ _ hk, glue_of_mem C _ _ hk]
  · rw [qy, glue_of_not_mem C _ _ hk, glue_of_not_mem C _ _ hk]

/-- The `X`-and-`Y`-weighted answer law, rewritten as a sum over `u = (X, Y)_{[n] ∖ C}`. -/
theorem l43_sigma_eq (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {i : COut C} (r : RR C X Y A B i) (s : X) (y₁ : Y) :
    ∑ x, ∑ y, uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = s then 1 else 0) x *
        wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y₁ then 1 else 0) y *
          margC C corr x y r.2.2 =
      ∑ u : COut C → X × Y, (if u i = (s, y₁) then 1 else 0) *
        (∏ k : {k // k ≠ i}, (G.pXgivenDM α x₀ (r.2.1 k) (u k).1 *
          G.pYgivenDM α y₀ (r.2.1 k) (u k).2)) * Kr C corr r.1 u r.2.2 := by
  have h1 : ∀ x, ∑ y, uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = s then 1 else 0) x *
      wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y₁ then 1 else 0) y *
        margC C corr x y r.2.2 =
      uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = s then 1 else 0) x *
        ∑ y, wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y₁ then 1 else 0) y *
          margC C corr x y r.2.2 := fun x => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
  simp only [h1]
  rw [l43_sum_uF G α x₀ C r]
  simp only [l43_sum_wF G α x₀ y₀ C r, Finset.mul_sum]
  rw [← Fintype.sum_prod_type',
    ← (Equiv.arrowProdEquivProdArrow (COut C) (fun _ => X) (fun _ => Y)).sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
  rw [l43_uF_glue G α x₀ C r, l43_wF_glue G α x₀ y₀ C r, l43_glue_qx C, l43_glue_qy C,
    Finset.prod_mul_distrib]
  have hm : margC C corr (qx C r.1 u) (qy C r.1 u) r.2.2 = Kr C corr r.1 u r.2.2 := rfl
  rw [hm]
  have hind : (if (u i).1 = s then (1 : ℝ) else 0) * (if (u i).2 = y₁ then 1 else 0) =
      if u i = (s, y₁) then 1 else 0 := by
    by_cases ha : (u i).1 = s <;> by_cases hb : (u i).2 = y₁ <;> simp [ha, hb, Prod.ext_iff]
  rw [← hind]
  ring

theorem l43_pDM_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w : X ⊕ Y) :
    0 ≤ G.pDM α x₀ y₀ w := by
  have hη : 0 < 1 - Game.eta α := by unfold Game.eta; linarith
  have hη' : 0 ≤ α - Game.eta α := by unfold Game.eta; linarith
  rcases w with m | m
  · simp only [Game.pDM, Game.pMA]
    split_ifs
    · positivity
    · exact mul_nonneg (by norm_num) (div_nonneg
        (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _) hη.le)
  · simp only [Game.pDM, Game.pMB]
    split_ifs
    · positivity
    · exact mul_nonneg (by norm_num) (div_nonneg
        (Finset.sum_nonneg fun _ _ => G.μ_nonneg _ _) hη.le)

variable {G α x₀ y₀}

/-- The normaliser `Z_X = ∏_{j ≠ i} ∑_z aW_j(z)` of `pX`. -/
noncomputable def l43ZX {i : COut C} (r : RR C X Y A B i) : ℝ :=
  ∏ j, if j = i.1 then 1 else ∑ z, aW G α x₀ (oFull x₀ C r) j z

/-- The normaliser `Z_Y` of `qY`. -/
noncomputable def l43ZY {i : COut C} (r : RR C X Y A B i) : ℝ :=
  ∏ j, if j = i.1 then 1 else ∑ z, bW G α y₀ (oFull x₀ C r) j z

theorem l43_uF_nonneg (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (s : X) (x : Fin n → X) :
    0 ≤ uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = s then 1 else 0) x :=
  Finset.prod_nonneg fun j _ => by
    split_ifs
    · dsimp only; split_ifs <;> norm_num
    · exact aW_nonneg _ hα0 hα1 _ _

theorem l43_wF_nonneg (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (y₁ : Y) (y : Fin n → Y) :
    0 ≤ wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y₁ then 1 else 0) y :=
  Finset.prod_nonneg fun j _ => by
    split_ifs
    · dsimp only; split_ifs <;> norm_num
    · exact bW_nonneg _ hα0 hα1 _ _

theorem l43_pX_mul (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (s : X) (x : Fin n → X) :
    pX G α x₀ i.1 (oFull x₀ C r) s x * l43ZX (G := G) (α := α) (x₀ := x₀) C r =
      uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = s then 1 else 0) x := by
  have hsum : ∑ x', uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = s then 1 else 0) x' =
      l43ZX (G := G) (α := α) (x₀ := x₀) C r := by
    rw [sum_uF, Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ _), one_mul]; rfl
  rw [pX, hsum]
  by_cases hZ : l43ZX (G := G) (α := α) (x₀ := x₀) C r = 0
  · rw [hZ, mul_zero]
    rw [← hsum] at hZ
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => l43_uF_nonneg C hα0 hα1 r s x).1 hZ x
      (Finset.mem_univ _)).symm
  · exact div_mul_cancel₀ _ hZ

theorem l43_qY_mul (hα0 : 0 < α) (hα1 : α < 1) {i : COut C} (r : RR C X Y A B i)
    (y₁ : Y) (y : Fin n → Y) :
    qY G α y₀ i.1 (oFull x₀ C r) y₁ y * l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r =
      wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y₁ then 1 else 0) y := by
  have hsum : ∑ y', wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y₁ then 1 else 0) y' =
      l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r := by
    rw [sum_wF, Finset.sum_ite_eq' Finset.univ y₁, if_pos (Finset.mem_univ _), one_mul]; rfl
  rw [qY, hsum]
  by_cases hZ : l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r = 0
  · rw [hZ, mul_zero]
    rw [← hsum] at hZ
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => l43_wF_nonneg C hα0 hα1 r y₁ y).1 hZ y
      (Finset.mem_univ _)).symm
  · exact div_mul_cancel₀ _ hZ

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- `Z_X Z_Y γ_{r,s,y}² = ∑_{x,y} uF_s(x) wF_y(y) P(v | x, y)` (`gamma_sq_eq` unnormalised). -/
theorem l43_Z_gam_sq (hα0 : 0 < α) (hα1 : α < 1)
    (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    {i : COut C} (r : RR C X Y A B i) (s : X) (y₁ : Y) :
    l43ZX (G := G) (α := α) (x₀ := x₀) C r *
        l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r * gam G α x₀ y₀ C St r s y₁ ^ 2 =
      ∑ x, ∑ y, uF G α x₀ i.1 (oFull x₀ C r) (fun z => if z = s then 1 else 0) x *
        wF G α y₀ i.1 (oFull x₀ C r) (fun z => if z = y₁ then 1 else 0) y *
          margC C St.corr x y r.2.2 := by
  rw [gam, opA, opB, gamma_sq_eq C St _ _ (pX_nonneg _ _ hα0 hα1 s) (qY_nonneg _ _ hα0 hα1 y₁)
    r.2.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← l43_pX_mul C hα0 hα1 r s x, ← l43_qY_mul C hα0 hα1 r y₁ y]
  ring

variable (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)

/-- `Hf` of the real experiment as `P₀ f D ∑_u 𝟙[u_i = q] ∏ P̂_{X|DM} P̂_{Y|DM} K / P(W_C)`. -/
theorem l43_Hf_eq {corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)}
    (hcorr : corr.IsProb) {i : COut C} (q : X × Y) (r : RR C X Y A B i) :
    (realSetup C hG hα0 hα1 hcorr).Hf i q r =
      P0 C G r.1 * fr C G r.1 r.2.2 * (∏ k : {k // k ≠ i}, G.pDM α x₀ y₀ (r.2.1 k)) *
        (∑ u : COut C → X × Y, (if u i = q then 1 else 0) *
          (∏ k : {k // k ≠ i}, (G.pXgivenDM α x₀ (r.2.1 k) (u k).1 *
            G.pYgivenDM α y₀ (r.2.1 k) (u k).2)) * Kr C corr r.1 u r.2.2) /
        (realSetup C hG hα0 hα1 hcorr).pW := by
  rw [Skew.SkewSetup.Hf, Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hp : ∀ k : {k // k ≠ i}, (realSetup C hG hα0 hα1 hcorr).ν (r.2.1 k) (u k) =
      G.pDM α x₀ y₀ (r.2.1 k) * (G.pXgivenDM α x₀ (r.2.1 k) (u k).1 *
        G.pYgivenDM α y₀ (r.2.1 k) (u k).2) := fun k => by
    show G.pHat α x₀ y₀ (r.2.1 k) (u k).1 (u k).2 = _
    rw [Game.pHat_eq]; ring
  simp only [hp, Finset.prod_mul_distrib]
  split_ifs
  · show P0 C G r.1 * _ * Kr C corr r.1 u r.2.2 * fr C G r.1 r.2.2 / _ = _
    ring
  · simp

/-- The factor `c_r` of BVY line 1404: `P_{R_{-i} Q_i | W_C}` is `μ(q) c_r γ_{r,q}²`. -/
noncomputable def l43cL (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    {i : COut C} (r : RR C X Y A B i) : ℝ :=
  P0 C G r.1 * fr C G r.1 r.2.2 * (∏ k : {k // k ≠ i}, G.pDM α x₀ y₀ (r.2.1 k)) *
    l43ZX (G := G) (α := α) (x₀ := x₀) C r *
      l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r /
        (realSetup C hG hα0 hα1 St.corr_isProb).pW

/-- BVY line 1404: `H_i(q, r) = c_r γ_{r,q}²` with `c_r` independent of `q`. -/
theorem l43_link (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (i : COut C) (q : X × Y) (r : RR C X Y A B i) :
    (realSetup C hG hα0 hα1 St.corr_isProb).Hf i q r =
      l43cL C hG hα0 hα1 St r * gam G α x₀ y₀ C St r q.1 q.2 ^ 2 := by
  obtain ⟨s, y₁⟩ := q
  rw [l43_Hf_eq C hG hα0 hα1, ← l43_sigma_eq G α x₀ y₀ C, ← l43_Z_gam_sq C hα0 hα1 St, l43cL]
  ring

theorem l43_cL_nonneg (St : QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (hW : 0 < probWC C G α x₀ y₀ St.corr) {i : COut C} (r : RR C X Y A B i) :
    0 ≤ l43cL C hG hα0 hα1 St r := by
  have hZX : 0 ≤ l43ZX (G := G) (α := α) (x₀ := x₀) C r :=
    Finset.prod_nonneg fun j _ => by
      split_ifs
      · norm_num
      · exact Finset.sum_nonneg fun z _ => aW_nonneg _ hα0 hα1 _ _
  have hZY : 0 ≤ l43ZY (G := G) (α := α) (x₀ := x₀) (y₀ := y₀) C r :=
    Finset.prod_nonneg fun j _ => by
      split_ifs
      · norm_num
      · exact Finset.sum_nonneg fun z _ => bW_nonneg _ hα0 hα1 _ _
  have hD : 0 ≤ ∏ k : {k // k ≠ i}, G.pDM α x₀ y₀ (r.2.1 k) :=
    Finset.prod_nonneg fun k _ => l43_pDM_nonneg G x₀ y₀ hα0 hα1 _
  have hpW : 0 ≤ (realSetup C hG hα0 hα1 St.corr_isProb).pW := by
    rw [pW_eq_probWC]; exact hW.le
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (P0_nonneg C _)
    (fr_nonneg C _ _)) hD) hZX) hZY) hpW

end L43
end BVY4
end MIPStar
