import Support.Sec7.Counting
import Mathlib.Data.ZMod.Basic

/-!
# From matrix tests to all labels on one uniform finite piece

The linear extension of a basis equation is computed by XOR along the
nonzero coordinates of a label. Its error grows only with the number of
coordinates, independently of the number of adjacent suffix pairs.
-/
noncomputable section
namespace Sec7.Counting
open Finset TestBridge TestBridge.Tuple

variable {α : Type*}

lemma charge_three (b x y z : Bool) (h : x = true → y = true → z = true → b = true) :
    charge b ≤ charge x + charge y + charge z := by
  cases x <;> cases y <;> cases z <;> cases b <;> simp [charge] at h ⊢
  all_goals norm_num

lemma failure_three (s : Finset α) (b x y z : α → Bool)
    (h : ∀ a, x a = true → y a = true → z a = true → b a = true) :
    failure s b ≤ failure s x + failure s y + failure s z := by
  unfold failure
  rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun a _ => charge_three _ _ _ _ (h a)) (Nat.cast_nonneg _)

lemma xor_switch (x y z : Bool) :
    decide (x = Bool.xor y z) = decide (y = Bool.xor x z) := by
  cases x <;> cases y <;> cases z <;> rfl

variable {V C B D X G : Type} {Y : D → Type} [Add V] [Zero V]
  (F : Data V C B D X G Y) (π : G → Equiv.Perm α) (bit : X → V → α → Bool)

/-- Tuple tests and adjacent basis tests in counting probability. -/
structure Predicates (s : Finset α) (δ : ℝ) : Prop where
  zero : ∀ w a, bit w 0 a = false
  add : ∀ w v z, failure s (fun a =>
    decide (bit w (v+z) a = Bool.xor (bit w v a) (bit w z a))) ≤ δ
  equiv : ∀ w c v, failure s (fun a =>
    decide (bit w v ((π (F.constant c)).symm a) = bit w (F.action c v) a)) ≤ δ
  stab : ∀ w g, failure s (fun a =>
    decide (bit w F.first ((π (F.stab g)).symm a) = bit w F.first a)) ≤ δ
  adjacent : ∀ d k, failure s (fun a =>
    decide (bit (F.before d k) (F.col d) ((π (F.root d)).symm a) =
      Bool.xor (bit (F.after d k) (F.row d) a) (bit (F.before d k) (F.col d) a))) ≤ δ

/-- The label represented by a list of row basis vectors. -/
def rowSum : List D → V
  | [] => 0
  | d :: ds => F.row d + rowSum ds

/-- XOR of the basis values (xᵢⱼ − I)aⱼ for the chosen rows. -/
def extend (w : X) : List D → α → Bool
  | [], _ => false
  | d :: ds, a =>
    Bool.xor (Bool.xor (bit w (F.col d) ((π (F.root d)).symm a)) (bit w (F.col d) a))
      (extend w ds a)

/-- The chosen equation indices must all describe the same adjacent pair. -/
def usesPair (w z : X) (d : D) : Prop :=
  ∃ k, F.before d k = w ∧ F.after d k = z

theorem extend_list (s : Finset α) (δ : ℝ) (h : Predicates F π bit s δ)
    (w z : X) (ds : List D) (hpair : ∀ d ∈ ds, usesPair F w z d) :
    failure s (fun a => decide (bit z (rowSum F ds) a = extend F π bit w ds a))
      ≤ 2 * (ds.length : ℝ) * δ := by
  induction ds with
  | nil => simp [rowSum, h.zero, extend, failure, charge]
  | cons d ds ih =>
    obtain ⟨k,hb,ha⟩ := hpair d List.mem_cons_self
    have hx := h.adjacent d k
    rw [hb, ha] at hx
    simp only [xor_switch (bit w (F.col d) _) (bit z (F.row d) _)] at hx
    have htail := ih fun d' hd => hpair d' (List.mem_cons_of_mem _ hd)
    have hadd := h.add z (F.row d) (rowSum F ds)
    have hbnd : δ + δ + 2 * (ds.length : ℝ) * δ = 2 * ((d :: ds).length : ℝ) * δ := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [← hbnd]
    refine (failure_three s _ _ _ _ ?_).trans (add_le_add (add_le_add hadd hx) htail)
    intro a ha' hx' ht'
    simp only [rowSum, extend, decide_eq_true_eq] at ha' hx' ht' ⊢
    rw [ha', hx', ht']

/-- Any supplied basis expansion with at most m nonzero coordinates gives
a uniform all-label bound of 2mδ. No group or ring identities are needed. -/
theorem all_labels (s : Finset α) (δ : ℝ) (hδ : 0 ≤ δ) (h : Predicates F π bit s δ)
    (w z : X) (m : ℕ) (rows : V → List D)
    (hsum : ∀ v, rowSum F (rows v) = v)
    (hlen : ∀ v, (rows v).length ≤ m)
    (hpair : ∀ v d, d ∈ rows v → usesPair F w z d) (v : V) :
    failure s (fun a => decide (bit z v a = extend F π bit w (rows v) a)) ≤
      2 * (m : ℝ) * δ := by
  have h₁ := extend_list F π bit s δ h w z (rows v) (hpair v)
  rw [hsum] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hlen v)) (by norm_num)) hδ)

variable {I A Λ : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype I] [Fintype Λ]
  [DecidableEq I] [DecidableEq α] [Fintype X] [Fintype V] [Fintype C] [Fintype B]
  [Fintype D] [∀ d, Fintype (Y d)]
  (E : Resolution α A) (P : Resolution I A) (t : Tr A) (piece : α → I)
  (W : X × V → A) (U : G → A) (r : ℝ)

/-- Select a nonempty piece with high signal, small relator errors, all
tuple predicates and all extended adjacent tests. Every conclusion is in
counting probability. A ratio R ≤ 2, for example, gives signal ≥ 1/8. -/
theorem extract_counting (hw : Rounded E P t piece W r)
    (hc : Completed E t piece U π r) (hr : 0 ≤ r) (hr' : r ≤ 1 / 256)
    (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (hzero : ∀ w, W (w,0) = 1)
    (full : X) (j : A) (hj : Un j)
    (hflip : t.Q (j * W (full,F.first) * star j + W (full,F.first)) ≤ 1 / 64)
    (R : ℝ) (hR : 0 < R)
    (ratio : ∀ a b, piece a = piece b → t.τ (E.p a) ≤ R * t.τ (E.p b))
    (bad : Finset I) (hbad : (∑ i ∈ bad, t.τ (P.p i)) ≤ 1 / 16)
    (rel : Λ → List G) :
    let bits := fun w v a => !(table E t W (w,v) a)
    let δ := R * (2 * ∑ u, budget t W U r (lhs F u) (rhs F u))
    ∃ i, i ∉ bad ∧ (fiber piece i).Nonempty ∧
      (1 / 4) / R ≤ failure (fiber piece i) (table E t W (full,F.first)) ∧
      (∀ l, failure (fiber piece i) (relOK π rel l) ≤
        R * (16 * ∑ k, relBudget t U r rel k)) ∧
      Predicates F π bits (fiber piece i) δ ∧
      ∀ (w z : X) (m : ℕ) (rows : V → List D),
        (∀ v, rowSum F (rows v) = v) → (∀ v, (rows v).length ≤ m) →
        (∀ v d, d ∈ rows v → usesPair F w z d) → ∀ v,
          failure (fiber piece i) (fun a => decide (bits z v a = extend F π bits w (rows v) a))
            ≤ 2 * (m : ℝ) * δ := by
  intro bits δ
  obtain ⟨bad',hsub,hb',hrel⟩ := filter_relators piece E P t U π r rel hc hle R
    hR.le ratio bad hbad
  obtain ⟨i,hi,hp,hs,hz,ha,he,hg,hadj⟩ := select_tuple F E P t piece W U π r hw hc
    hr hr' hstar hone hle hzero full j hj hflip bad' hb'
  have hh (ok : α → Bool) := transfer_counting piece E P t hle R ratio i hp ok
  have hs' : (1 / 4) / R ≤ failure (fiber piece i) (table E t W (full,F.first)) := by
    rw [div_le_iff₀ hR, mul_comm]
    exact hs.trans (hh _).2
  have liftBound (ok : α → Bool)
      (h : Extract.conditional E P t piece ok i ≤ 2 * ∑ u, budget t W U r (lhs F u) (rhs F u)) :
      failure (fiber piece i) ok ≤ δ :=
    (hh ok).1.trans (mul_le_mul_of_nonneg_left h hR.le)
  have hpred : Predicates F π bits (fiber piece i) δ :=
    ⟨hz, fun w v z => liftBound _ (ha w v z), fun w c v => liftBound _ (he w c v),
      fun w g => liftBound _ (hg w g), fun d k => liftBound _ (hadj d k)⟩
  have hδ : 0 ≤ δ := mul_nonneg hR.le (mul_nonneg (by norm_num)
    (sum_nonneg fun u _ => budget_nonneg t W U r hr (lhs F u) (rhs F u)))
  exact ⟨i, fun h => hi (hsub h), nonempty_fiber piece E P t hle i hp, hs',
    hrel i hi hp, hpred, all_labels F π bits (fiber piece i) δ hδ hpred⟩


end Sec7.Counting

namespace Sec7.Counting
open Finset TestBridge.Tuple
variable {α : Type*} {ι C B D X G : Type} {Y : D → Type}
  [Fintype ι] [DecidableEq ι]

/-- Canonical coordinate list for a binary vector. The map d selects the
test type with the given letter and basis coordinate. -/
def binaryRows (d : ι → D) (v : ι → ZMod 2) :=
  (univ.filter (fun i => v i ≠ 0)).toList.map d

variable (F : Data (ι → ZMod 2) C B D X G Y) (d : ι → D)

theorem binary_sum (hbasis : ∀ i j, F.row (d i) j = if i = j then 1 else 0)
    (v : ι → ZMod 2) : rowSum F (binaryRows d v) = v := by
  have hsum (ds : List D) : rowSum F ds = (ds.map F.row).sum := by
    induction ds with
    | nil => rfl
    | cons a ds ih => rw [rowSum, List.map_cons, List.sum_cons, ih]
  rw [hsum, binaryRows, List.map_map, sum_map_toList]
  funext j
  rw [sum_apply, sum_filter, sum_eq_single j]
  · simp only [Function.comp_apply, hbasis, ↓reduceIte]
    by_cases h : v j = 0
    · simp [h]
    have hh := ZMod.natCast_zmod_val (v j)
    have hv := ZMod.val_lt (v j)
    rcases (show (v j).val = 0 ∨ (v j).val = 1 by omega) with hv0 | hv1
    · rw [hv0, Nat.cast_zero] at hh
      exact (h hh.symm).elim
    · rw [hv1, Nat.cast_one] at hh
      simpa [h] using hh
  · intro i _ hij
    simp [hbasis, hij]
  · simp

/-- The explicit extension on F₂^ι uses at most card ι row equations.
For each adjacent pair supply its one tested equation per basis row. -/
theorem binary_adjacent (π : G → Equiv.Perm α)
    (bit : X → (ι → ZMod 2) → α → Bool)
    (s : Finset α) (δ : ℝ) (hδ : 0 ≤ δ) (h : Predicates F π bit s δ)
    (w z : X) (hbasis : ∀ i j, F.row (d i) j = if i = j then 1 else 0)
    (hpair : ∀ i, usesPair F w z (d i)) (v : ι → ZMod 2) :
    failure s (fun a => decide
      (bit z v a = extend F π bit w (binaryRows d v) a)) ≤ 2 * (Fintype.card ι : ℝ) * δ := by
  refine all_labels F π bit s δ hδ h w z (Fintype.card ι) (binaryRows d)
    (binary_sum F d hbasis) ?_ ?_ v
  · intro u
    rw [binaryRows, List.length_map, length_toList]
    exact card_le_univ _
  · intro u e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact hpair i


end Sec7.Counting
