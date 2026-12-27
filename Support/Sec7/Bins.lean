import Support.Sec7.Matching
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-!
# Common logarithmic bins and permutation completion for Section 7

A finite averaging proof selects a single shift for all generators. Its primitive
is piecewise affine with one breakpoint per vertex. A separate finite induction
extends each retained partial matching to a permutation preserving the bins.
-/

noncomputable section
open Finset
namespace Sec7.Bins

variable {A S : Type*}

private def knot (x : ℝ) : ℝ := (⌊x⌋ : ℝ) + 1 - x

private def prim (x t : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) * t + max 0 (t - knot x)

private theorem prim_zero (x : ℝ) : prim x 0 = 0 := by
  have hk : 0 ≤ knot x := sub_nonneg.mpr (Int.lt_floor_add_one x).le
  rw [prim, max_eq_left (sub_nonpos.mpr hk), mul_zero, add_zero]

private theorem prim_one (x : ℝ) : prim x 1 = x := by
  have hk : knot x ≤ 1 := by unfold knot; linarith only [Int.floor_le x]
  rw [prim, max_eq_right (sub_nonneg.mpr hk)]
  unfold knot
  ring

private theorem prim_inc (x a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hgap : knot x ≤ a ∨ b ≤ knot x) :
    prim x b - prim x a = (⌊x + a⌋ : ℝ) * (b - a) := by
  rcases hgap with h|h
  · have hf : ⌊x + a⌋ = ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      unfold knot at h
      constructor <;> linarith only [h, Int.lt_floor_add_one x, hab, hb]
    rw [prim, prim, max_eq_right (sub_nonneg.mpr (h.trans hab.le)),
      max_eq_right (sub_nonneg.mpr h), hf]
    push_cast
    ring
  · have hf : ⌊x + a⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      unfold knot at h
      constructor <;> linarith only [h, Int.floor_le x, ha, hab]
    rw [prim, prim, max_eq_left (sub_nonpos.mpr h),
      max_eq_left (sub_nonpos.mpr (hab.le.trans h)), hf]
    ring

private def span (x y t : ℝ) : ℝ :=
  if x ≤ y then prim y t - prim x t else prim x t - prim y t

private theorem span_zero (x y : ℝ) : span x y 0 = 0 := by simp [span, prim_zero]

private theorem span_one (x y : ℝ) : span x y 1 = |x - y| := by
  simp only [span, prim_one]
  split
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]

private theorem crossing (x y a : ℝ) (hxy : x ≤ y) :
    (if ⌊x+a⌋ = ⌊y+a⌋ then (0 : ℝ) else 1) ≤ (⌊y+a⌋ : ℝ) - ⌊x+a⌋ := by
  have hl : ⌊x+a⌋ ≤ ⌊y+a⌋ := Int.floor_mono (add_le_add_left hxy a)
  split
  · rename_i he
    rw [he, sub_self]
  · rename_i hn
    have h : (1 : ℤ) ≤ ⌊y+a⌋ - ⌊x+a⌋ := by omega
    exact_mod_cast h

private theorem span_inc (x y a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : knot x ≤ a ∨ b ≤ knot x) (hy : knot y ≤ a ∨ b ≤ knot y) :
    (if ⌊x+a⌋ = ⌊y+a⌋ then (0 : ℝ) else 1) * (b - a) ≤
      span x y b - span x y a := by
  have px := prim_inc x a b ha hab hb hx
  have py := prim_inc y a b ha hab hb hy
  by_cases h : x ≤ y
  · simp only [span, if_pos h]
    have z := mul_le_mul_of_nonneg_right (crossing x y a h) (sub_nonneg.mpr hab.le)
    linarith only [px, py, z]
  · simp only [span, if_neg h]
    have z := mul_le_mul_of_nonneg_right (crossing y x a (le_of_not_ge h))
      (sub_nonneg.mpr hab.le)
    simp only [eq_comm (a := ⌊y+a⌋)] at z
    linarith only [px, py, z]

variable [Fintype A] [Fintype S]

/-- Total directed coupling weight split across different bins. -/
def splitMass (q : S → A → A → ℝ) (bin : A → ℤ) : ℝ :=
  ∑ s, ∑ x, ∑ y, if bin x = bin y then 0 else q s x y

private def potential (q : S → A → A → ℝ) (f : A → ℝ) (t : ℝ) : ℝ :=
  ∑ s, ∑ x, ∑ y, q s x y * span (f x) (f y) t

private theorem gap (q : S → A → A → ℝ) (hq : ∀ s x y, 0 ≤ q s x y)
    (f : A → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hgap : ∀ x, knot (f x) ≤ a ∨ b ≤ knot (f x)) :
    splitMass q (fun x => ⌊f x + a⌋) * (b - a) ≤ potential q f b - potential q f a := by
  simp only [splitMass, potential, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left
    (span_inc (f x) (f y) a b ha hab hb (hgap x) (hgap y)) (hq s x y)
  simpa only [← mul_assoc, mul_ite, mul_zero, mul_one, mul_sub] using h

private theorem growth [DecidableEq A] (q : S → A → A → ℝ) (hq : ∀ s x y, 0 ≤ q s x y)
    (f : A → ℝ) (k : ℝ) (R : Finset A) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (cover : ∀ x, a < knot (f x) → knot (f x) < b → x ∈ R)
    (bad : ∀ t, 0 ≤ t → t < 1 → k < splitMass q (fun x => ⌊f x + t⌋)) :
    k * (b - a) < potential q f b - potential q f a := by
  induction R using Finset.strongInductionOn generalizing a b with
  | _ R ih =>
    by_cases inside : ∃ x, a < knot (f x) ∧ knot (f x) < b
    · obtain ⟨x, hax, hxb⟩ := inside
      have hl := erase_ssubset (cover x hax hxb)
      have left := ih (R.erase x) hl a (knot (f x)) ha hax (hxb.le.trans hb)
        (fun y hay hyx => mem_erase.mpr
          ⟨ne_of_apply_ne (fun z => knot (f z)) hyx.ne, cover y hay (hyx.trans hxb)⟩)
      have right := ih (R.erase x) hl (knot (f x)) b (ha.trans hax.le) hxb hb
        (fun y hxy hyb => mem_erase.mpr
          ⟨ne_of_apply_ne (fun z => knot (f z)) hxy.ne', cover y (hax.trans hxy) hyb⟩)
      linarith only [left, right]
    · have hgap : ∀ x, knot (f x) ≤ a ∨ b ≤ knot (f x) := by
        intro x
        by_cases h : a < knot (f x)
        · exact Or.inr (le_of_not_gt fun hx => inside ⟨x, h, hx⟩)
        · exact Or.inl (le_of_not_gt h)
      exact (mul_lt_mul_of_pos_right (bad a ha (hab.trans_le hb)) (sub_pos.mpr hab)).trans_le
        (gap q hq f a b ha hab hb hgap)

/-- A single shift works for the whole finite family of directed weighted graphs. -/
theorem commonShift (q : S → A → A → ℝ) (hq : ∀ s x y, 0 ≤ q s x y) (f : A → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ splitMass q (fun x => ⌊f x + t⌋) ≤
      ∑ s, ∑ x, ∑ y, q s x y * |f x - f y| := by
  classical
  by_contra! h
  have low := growth q hq f _ univ 0 1 le_rfl zero_lt_one le_rfl
    (fun x _ _ => mem_univ x) h
  simp [potential, span_zero, span_one] at low


private theorem log_one_side (x y q : ℝ) (hy : 0 < y) (hyx : y ≤ x) (hq : q ≤ y) :
    q * (Real.log x - Real.log y) ≤ x - y := by
  have hx := hy.trans_le hyx
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  have h := mul_le_mul_of_nonneg_left hl hy.le
  rw [mul_sub y (x / y) 1, mul_div_cancel₀ _ hy.ne', mul_one] at h
  exact (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr (Real.log_le_log hy hyx))).trans h

/-- Overlap is bounded by both marginal weights, which cancels the log singularity. -/
theorem weightedLog (x y q : ℝ) (hx : 0 < x) (hy : 0 < y) (qx : q ≤ x) (qy : q ≤ y) :
    q * |Real.log x - Real.log y| ≤ |x - y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_one_side x y q hy h qy
  · rw [abs_sub_comm, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_one_side y x q hx h qx

def grid (w : A → ℝ) (d t : ℝ) (x : A) : ℤ := ⌊Real.log (w x) / d + t⌋

omit [Fintype A] in
theorem grid_ratio (w : A → ℝ) (hw : ∀ a, 0 < w a) (d t : ℝ) (hd : 0 < d)
    (x y : A) (e : grid w d t x = grid w d t y) : w x ≤ Real.exp d * w y := by
  unfold grid at e
  have h := Int.lt_floor_add_one (Real.log (w x) / d + t)
  rw [e] at h
  have hdiv : (Real.log (w x) - Real.log (w y)) / d ≤ 1 := by
    rw [sub_div]
    linarith only [h, Int.floor_le (Real.log (w y) / d + t)]
  have hlog : Real.log (w x) ≤ d + Real.log (w y) := by
    linarith only [(div_le_iff₀ hd).mp hdiv]
  have hh := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (hw x), Real.exp_add, Real.exp_log (hw y)] at hh

/-- Mean weights are constant on each grid cell. -/
def mean (bin : A → ℤ) (w : A → ℝ) (x : A) : ℝ :=
  let D := univ.filter fun y => bin y = bin x
  (∑ y ∈ D, w y) / (D.card : ℝ)

theorem mean_eq (bin : A → ℤ) (w : A → ℝ) {x y : A} (h : bin x = bin y) :
    mean bin w x = mean bin w y := by simp only [mean, h]

theorem mean_sum (bin : A → ℤ) (w : A → ℝ) : ∑ x, mean bin w x = ∑ x, w x := by
  have hm : ∀ x ∈ (univ : Finset A), bin x ∈ univ.image bin :=
    fun _ => mem_image_of_mem bin
  rw [← sum_fiberwise_of_maps_to hm (mean bin w), ← sum_fiberwise_of_maps_to hm w]
  apply sum_congr rfl
  intro z hz
  let D := univ.filter fun y => bin y = z
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  have hd : 0 < (D.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)
  calc
    _ = ∑ _y ∈ D, ((∑ y ∈ D, w y) / (D.card : ℝ)) := by
      apply sum_congr rfl
      intro y hy
      exact mean_eq bin w (mem_filter.mp hy).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hd.ne']

theorem mean_bounds (bin : A → ℤ) (w : A → ℝ) (r : ℝ)
    (hr : ∀ x y, bin x = bin y → w x ≤ r * w y) (x : A) :
    mean bin w x ≤ r * w x ∧ w x ≤ r * mean bin w x := by
  let D := univ.filter fun y => bin y = bin x
  have hd : 0 < (D.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
  change (∑ y ∈ D, w y) / (D.card : ℝ) ≤ _ ∧
    w x ≤ r * ((∑ y ∈ D, w y) / (D.card : ℝ))
  constructor
  · rw [div_le_iff₀ hd, mul_comm (r * w x), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => hr y x (mem_filter.mp hy).2
  · rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm (w x), ← nsmul_eq_mul, ← sum_const, mul_sum]
    exact sum_le_sum fun y hy => hr x y (mem_filter.mp hy).2.symm

variable [DecidableEq A]

/-- Extend every mutual edge inside one bin. The target swap preserves all
previously matched edges by injectivity on the mutually chosen pairs. -/
theorem complete (f g : A → A) (bin : A → ℤ) :
    ∃ σ : Equiv.Perm A, (∀ x, bin (σ x) = bin x) ∧
      ∀ x, g (f x) = x → bin (f x) = bin x → σ x = f x := by
  suffices h : ∀ T : Finset A, ∃ σ : Equiv.Perm A, (∀ x, bin (σ x) = bin x) ∧
      ∀ x ∈ T, g (f x) = x → bin (f x) = bin x → σ x = f x by
    obtain ⟨σ, hσ, hkeep⟩ := h univ
    exact ⟨σ, hσ, fun x => hkeep x (mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨Equiv.refl A, fun _ => rfl, by simp⟩
  | @insert x T hx ih =>
    obtain ⟨σ, hσ, hkeep⟩ := ih
    by_cases ok : g (f x) = x ∧ bin (f x) = bin x
    · refine ⟨σ.trans (Equiv.swap (σ x) (f x)), ?_, ?_⟩
      · intro y
        rw [Equiv.trans_apply]
        by_cases h : σ y = σ x
        · rw [h, Equiv.swap_apply_left, ok.2, σ.injective h]
        by_cases k : σ y = f x
        · rw [k, Equiv.swap_apply_right, hσ x, ← ok.2, ← k, hσ]
        rw [Equiv.swap_apply_of_ne_of_ne h k, hσ]
      · intro y hy hgy hby
        rcases mem_insert.mp hy with rfl|hy
        · exact Equiv.swap_apply_left _ _
        have hn : y ≠ x := fun e => hx (e ▸ hy)
        have hfy := hkeep y hy hgy hby
        have hm : σ y ≠ f x := by
          intro eq
          exact hn (hgy.symm.trans ((congrArg g (hfy.symm.trans eq)).trans ok.1))
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hn) hm, hfy]
    · refine ⟨σ, hσ, ?_⟩
      intro y hy hgy hby
      rcases mem_insert.mp hy with rfl|hy
      · exact (ok ⟨hgy, hby⟩).elim
      · exact hkeep y hy hgy hby

/-- Mass of a family of couplings missed by a family of permutations. -/
def missed (p : S → A → A → ℝ) (σ : S → Equiv.Perm A) : ℝ :=
  ∑ s, ∑ x, ∑ y, if σ s x = y then 0 else p s x y

/-- Finite construction starting at mutual matchings. E bounds the discarded
coupling mass and D bounds the total discrepancy on the matched pairs.
Each pair retained by the common grid is implemented exactly. -/
theorem fromMatching (p : S → A → A → ℝ) (w : A → ℝ)
    (hp : ∀ s x y, 0 ≤ p s x y) (hw : ∀ x, 0 < w x)
    (hr : ∀ s x, ∑ y, p s x y = w x) (hc : ∀ s y, ∑ x, p s x y = w y)
    (f g : S → A → A) (E D d : ℝ) (hd : 0 < d)
    (hE : (∑ s, ∑ x, ∑ y, if f s x = y ∧ g s y = x then 0 else p s x y) ≤ E)
    (hD : (∑ s, ∑ x, ∑ y, if f s x = y ∧ g s y = x then |w x - w y| else 0) ≤ D) :
    ∃ (t : ℝ) (σ : S → Equiv.Perm A), 0 ≤ t ∧ t < 1 ∧
      (∀ s x, grid w d t (σ s x) = grid w d t x) ∧
      (∀ s x, g s (f s x) = x → grid w d t (f s x) = grid w d t x → σ s x = f s x) ∧
      missed p σ ≤ E + D / d := by
  let q (s : S) (x y : A) := if f s x = y ∧ g s y = x then p s x y else 0
  have hq : ∀ s x y, 0 ≤ q s x y := by
    intro s x y
    unfold q
    split <;> simp [hp]
  obtain ⟨t, ht, ht', hshift⟩ := commonShift q hq (fun x => Real.log (w x) / d)
  let bin := grid w d t
  have hsplit : splitMass q bin ≤ D / d := by
    refine hshift.trans (le_trans ?_ (div_le_div_of_nonneg_right hD hd.le))
    simp only [sum_div]
    refine sum_le_sum fun s _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have px : p s x y ≤ w x := (single_le_sum (f := p s x)
      (fun i _ => hp s x i) (mem_univ y)).trans_eq (hr s x)
    have py : p s x y ≤ w y := (single_le_sum (f := fun i => p s i y)
      (fun i _ => hp s i y) (mem_univ x)).trans_eq (hc s y)
    by_cases h : f s x = y ∧ g s y = x
    · simp only [q, if_pos h, ← sub_div, abs_div, abs_of_pos hd, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (weightedLog _ _ _ (hw x) (hw y) px py) hd.le
    · simp [q, h]
  obtain ⟨σ, hσ⟩ := Classical.axiomOfChoice fun s => complete (f s) (g s) bin
  refine ⟨t, σ, ht, ht', fun s => (hσ s).1, fun s => (hσ s).2, ?_⟩
  refine le_trans ?_ (add_le_add hE hsplit)
  simp only [missed, splitMass, ← sum_add_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : f s x = y ∧ g s y = x
  · by_cases e : bin x = bin y
    · have he : σ s x = y := ((hσ s).2 x (by rw [h.1, h.2]) (by rw [h.1, e])).trans h.1
      simp [e, h, he]
    · simp only [q, if_pos h, if_neg e, zero_add]
      split <;> simp [hp]
  · simp only [q, if_neg h, ite_self, add_zero]
    split <;> simp [hp]

/-- From the two conditional collision bounds per generator to a single grid,
one permutation per generator, and mean weights preserving the original total.
The overlap loss is summed over all generators. The distortion bound does not
involve the number of atoms or the least atom weight. -/
theorem fromCollisions [Nonempty A] (p : S → A → A → ℝ) (w : A → ℝ)
    (hp : ∀ s x y, 0 ≤ p s x y) (hw : ∀ x, 0 < w x)
    (hr : ∀ s x, ∑ y, p s x y = w x) (hc : ∀ s y, ∑ x, p s x y = w y)
    (ε δ : S → ℝ) (d : ℝ) (hd : 0 < d)
    (hε : ∀ s, ∑ x, Matching.collision (w x) (p s x) ≤ ε s)
    (hδ : ∀ s, ∑ y, Matching.collision (w y) (fun x => p s x y) ≤ δ s) :
    ∃ (t : ℝ) (σ : S → Equiv.Perm A), 0 ≤ t ∧ t < 1 ∧
      (∀ s x, grid w d t (σ s x) = grid w d t x) ∧
      (∀ s x, mean (grid w d t) w (σ s x) = mean (grid w d t) w x) ∧
      (∑ x, mean (grid w d t) w x) = (∑ x, w x) ∧
      (∀ x, mean (grid w d t) w x ≤ Real.exp d * w x ∧
        w x ≤ Real.exp d * mean (grid w d t) w x) ∧
      missed p σ ≤ (∑ s, (ε s + δ s)) + (∑ s, (ε s + δ s)) / d := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun s =>
    Matching.mutualMatching (p s) w w (hp s) hw hw (hr s) (hc s) (ε s) (δ s) (hε s) (hδ s)
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hf
  obtain ⟨t, σ, ht, ht', hbin, _, hmiss⟩ :=
    fromMatching p w hp hw hr hc f g (∑ s, (ε s + δ s)) (∑ s, (ε s + δ s)) d hd
      (by exact sum_le_sum fun s _ => (hg s).2.2.1)
      (by exact sum_le_sum fun s _ => (hg s).2.2.2)
  exact ⟨t, σ, ht, ht', hbin, fun s x => mean_eq _ w (hbin s x), mean_sum _ w,
    mean_bounds _ w _ (grid_ratio w hw d t hd), hmiss⟩


end Sec7.Bins
