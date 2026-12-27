import Support.Sec7.Outcome
import Support.Sec7.AllLabels
import Support.Sec5.Chains
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Uniform tables on an invariant finite piece

All functions on the ambient vertices are allowed. Distances and tests see
only the selected piece. The rules and the letter operations are independent
of the varying set of suffixes and of the instance sets in the adjacent tests.
-/
noncomputable section
namespace Sec5.Tables
open Finset Sec7 Sec7.Counting Sec7.TestBridge Sec7.BinTransport

variable {α V C B D X G S J : Type} {Y : D → Type} {P : Finset α}

def worst {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty f

lemma worst_le {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {r : ℝ}
    (h : ∀ i, f i ≤ r) : worst f ≤ r :=
  sup'_le _ _ fun i _ => h i

lemma le_worst {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) (i : I) :
    f i ≤ worst f := le_sup' _ (mem_univ i)

/-- The normalized Hamming distance restricted to a specified piece. -/
def err (P : Finset α) (x y : α → Bool) : ℝ :=
  failure P fun a => decide (x a = y a)

lemma err_nn (P : Finset α) (x y : α → Bool) : 0 ≤ err P x y := by
  rw [err, failure_card]
  positivity

lemma err_le_one (P : Finset α) (x y : α → Bool) : err P x y ≤ 1 := by
  rw [err, failure_card]
  by_cases hp : P.Nonempty
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hp)), one_mul]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  · simp [not_nonempty_iff_eq_empty.mp hp]

@[simp] lemma err_self (P : Finset α) (x : α → Bool) : err P x x = 0 := by
  simp [err, Counting.failure, charge]

lemma err_comm (P : Finset α) (x y : α → Bool) : err P x y = err P y x := by
  unfold err
  congr 1
  funext a
  cases x a <;> cases y a <;> rfl

lemma err_triangle (P : Finset α) (x y z : α → Bool) :
    err P x z ≤ err P x y + err P y z := by
  unfold err Counting.failure
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  dsimp only
  cases x a <;> cases y a <;> cases z a <;> norm_num [charge]

lemma err_xor (P : Finset α) (x y x' y' : α → Bool) :
    err P (fun a => Bool.xor (x a) (y a)) (fun a => Bool.xor (x' a) (y' a)) ≤
      err P x x' + err P y y' := by
  unfold err Counting.failure
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  dsimp only
  cases x a <;> cases y a <;> cases x' a <;> cases y' a <;> norm_num [charge]

def Preserves (P : Finset α) (π : G → Equiv.Perm α) : Prop :=
  ∀ g a, π g a ∈ P ↔ a ∈ P

lemma preserves_signed {τ : J → Equiv.Perm α} (h : Preserves P τ) :
    Preserves P (permutations τ) := by
  rintro (s|s) a
  · exact h s a
  · simpa [permutations] using (h s ((τ s).symm a)).symm

lemma err_push {π : G → Equiv.Perm α} (h : Preserves P π) (g : G) (x y : α → Bool) :
    err P (push (π g) x) (push (π g) y) = err P x y := by
  unfold err Counting.failure
  congr 1
  symm
  apply sum_equiv (π g) (fun a => (h g a).symm)
  intro a _
  simp [push]

/-- The ambient vertex set may include points outside the selected piece.
Such points never enter the distance. -/
structure Table (V : Type) {α : Type} (P : Finset α) where
  bit : V → α → Bool

instance [Finite V] [Finite α] : Finite (Table V P) :=
  Finite.of_injective Table.bit (by rintro ⟨x⟩ ⟨y⟩ h; exact congrArg Table.mk h)

instance : Zero (Table V P) := ⟨⟨fun _ _ => false⟩⟩

@[simp] lemma zero_bit (v : V) (a : α) : (0 : Table V P).bit v a = false := rfl

section Metric
variable [Fintype V] [Zero V]

instance : PseudoMetricSpace (Table V P) where
  dist x y := worst fun v => err P (x.bit v) (y.bit v)
  dist_self x := by
    apply le_antisymm (worst_le fun v => (err_self _ _).le)
    exact (err_nn _ _ _).trans (le_worst (fun v => err P (x.bit v) (x.bit v)) (0 : V))
  dist_comm x y := congrArg worst (funext fun _ => err_comm _ _ _)
  dist_triangle x y z := worst_le fun v =>
    (err_triangle P (x.bit v) (y.bit v) (z.bit v)).trans
      (add_le_add (le_worst (fun i => err P (x.bit i) (y.bit i)) v)
        (le_worst (fun i => err P (y.bit i) (z.bit i)) v))

lemma coord_le (x y : Table V P) (v : V) : err P (x.bit v) (y.bit v) ≤ dist x y :=
  le_worst (fun i => err P (x.bit i) (y.bit i)) v

lemma dist_le {x y : Table V P} {r : ℝ}
    (h : ∀ v, err P (x.bit v) (y.bit v) ≤ r) : dist x y ≤ r :=
  worst_le h

theorem dist_le_one (x y : Table V P) : dist x y ≤ 1 :=
  dist_le fun _ => err_le_one _ _ _

lemma signal (x : Table V P) (v : V) :
    failure P (fun a => !(x.bit v a)) ≤ dist x 0 := by
  have he : (fun a => !(x.bit v a)) = fun a => decide (x.bit v a = false) := by
    funext a
    cases x.bit v a <;> rfl
  rw [he]
  exact coord_le x 0 v

end Metric

/-- Fields that remain fixed as the suffix set varies. -/
structure Rules (V C B D G : Type) where
  first : V
  constant : C → G
  action : C → V → V
  stab : B → G
  root : D → G
  row : D → V
  col : D → V

def rules (F : Tuple.Data V C B D X G Y) : Rules V C B D G :=
  ⟨F.first, F.constant, F.action, F.stab, F.root, F.row, F.col⟩

abbrev Test (V C B : Type) := Unit ⊕ (V × V) ⊕ (C × V) ⊕ B

variable (R : Rules V C B D G) (π : G → Equiv.Perm α)

section Defect
variable [Zero V] [Add V]

def lhs (x : Table V P) : Test V C B → α → Bool
  | .inl _ => x.bit 0
  | .inr (.inl (v,w)) => x.bit (v+w)
  | .inr (.inr (.inl (c,v))) => push (π (R.constant c)) (x.bit v)
  | .inr (.inr (.inr b)) => push (π (R.stab b)) (x.bit R.first)

def rhs (x : Table V P) : Test V C B → α → Bool
  | .inl _ => fun _ => false
  | .inr (.inl (v,w)) => fun a => Bool.xor (x.bit v a) (x.bit w a)
  | .inr (.inr (.inl (c,v))) => x.bit (R.action c v)
  | .inr (.inr (.inr _)) => x.bit R.first

variable [Fintype V] [Fintype C] [Fintype B]

def defect (x : Table V P) : ℝ :=
  worst fun t => err P (lhs R π x t) (rhs R x t)

lemma test_le (x : Table V P) (t : Test V C B) :
    err P (lhs R π x t) (rhs R x t) ≤ defect R π x :=
  le_worst (fun i => err P (lhs R π x i) (rhs R x i)) t

lemma defect_le (x : Table V P) {δ : ℝ}
    (h : ∀ t, err P (lhs R π x t) (rhs R x t) ≤ δ) : defect R π x ≤ δ :=
  worst_le h

lemma defect_nn (x : Table V P) : 0 ≤ defect R π x :=
  (err_nn _ _ _).trans (test_le R π x (.inl ()))

lemma defect_le_one (x : Table V P) : defect R π x ≤ 1 :=
  defect_le R π x fun _ => err_le_one _ _ _

@[simp] theorem defect_zero : defect R π (0 : Table V P) = 0 := by
  refine le_antisymm (defect_le R π _ ?_) (defect_nn R π _)
  rintro (_|⟨v,w⟩|⟨c,v⟩|b) <;> exact (err_self P (fun _ => false)).le

theorem defect_lipschitz (hp : Preserves P π) (x y : Table V P) :
    defect R π x ≤ defect R π y + 3 * dist x y := by
  refine defect_le R π x fun t => ?_
  have h₁ : err P (lhs R π x t) (lhs R π y t) ≤ dist x y := by
    rcases t with _|⟨v,w⟩|⟨c,v⟩|b
    · exact coord_le x y 0
    · exact coord_le x y (v+w)
    · rw [lhs,lhs,err_push hp]
      exact coord_le x y v
    · rw [lhs,lhs,err_push hp]
      exact coord_le x y R.first
  have h₂ : err P (rhs R x t) (rhs R y t) ≤ dist x y + dist x y := by
    rcases t with _|⟨v,w⟩|⟨c,v⟩|b
    · rw [rhs,rhs,err_self]
      exact add_nonneg dist_nonneg dist_nonneg
    · exact (err_xor P (x.bit v) (x.bit w) (y.bit v) (y.bit w)).trans
        (add_le_add (coord_le x y v) (coord_le x y w))
    · exact (coord_le x y (R.action c v)).trans (le_add_of_nonneg_right dist_nonneg)
    · exact (coord_le x y R.first).trans (le_add_of_nonneg_right dist_nonneg)
  rw [err_comm] at h₂
  refine (err_triangle P _ (lhs R π y t) _).trans
    ((add_le_add h₁ ((err_triangle P _ (rhs R y t) _).trans
      (add_le_add (test_le R π y t) h₂))).trans ?_)
  linarith

theorem low_defect (F : Tuple.Data V C B D X G Y)
    (bits : X → V → α → Bool) {δ : ℝ} (pred : Predicates F π bits P δ) (w : X) :
    defect (rules F) π (⟨bits w⟩ : Table V P) ≤ δ := by
  refine defect_le _ _ _ ?_
  rintro (_|⟨v,z⟩|⟨c,v⟩|b)
  · have hn := (err_nn _ _ _).trans (show err P (bits w (0+0))
        (fun a => Bool.xor (bits w 0 a) (bits w 0 a)) ≤ δ from pred.add w 0 0)
    have hz : bits w 0 = fun _ => false := funext (pred.zero w)
    change err P (bits w 0) (fun _ => false) ≤ δ
    rwa [hz,err_self]
  · exact pred.add w v z
  · exact pred.equiv w c v
  · exact pred.stab w b

end Defect

/-- XOR extension on a list of coordinates. -/
def combine (x : Table V P) : List D → α → Bool
  | [], _ => false
  | d :: ds, a =>
    Bool.xor (Bool.xor (x.bit (R.col d) ((π (R.root d)).symm a)) (x.bit (R.col d) a))
      (combine x ds a)

lemma combine_zero (ds : List D) : combine R π (0 : Table V P) ds = fun _ => false := by
  induction ds with
  | nil => rfl
  | cons d ds ih => funext a; simp only [combine, zero_bit, ih]; rfl

lemma combine_lipschitz [Fintype V] [Zero V] (hp : Preserves P π)
    (x y : Table V P) (ds : List D) :
    err P (combine R π x ds) (combine R π y ds) ≤ 2 * (ds.length : ℝ) * dist x y := by
  induction ds with
  | nil =>
    change err P (fun _ => false) (fun _ => false) ≤ _
    simp
  | cons d ds ih =>
    let g := R.root d
    let v := R.col d
    have h := err_xor P (push (π g) (x.bit v)) (x.bit v) (push (π g) (y.bit v)) (y.bit v)
    rw [err_push hp] at h
    have he := h.trans (add_le_add (coord_le x y v) (coord_le x y v))
    let c (z : Table V P) := fun a => Bool.xor (push (π g) (z.bit v) a) (z.bit v a)
    refine (err_xor P (c x) (combine R π x ds) (c y) (combine R π y ds)).trans
      ((add_le_add he ih).trans ?_)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

lemma combine_extend [Zero V] [Add V] (F : Tuple.Data V C B D X G Y)
    (bits : X → V → α → Bool) (w : X) (ds : List D) :
    combine (rules F) π (⟨bits w⟩ : Table V P) ds = extend F π bits w ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    funext a
    rw [combine,ih,extend]
    rfl

abbrev Vec (m : ℕ) := Fin m → ZMod 2
variable {m : ℕ}

section Step
variable (R : Rules (Vec m) C B D G)

/-- A letter selects the equation type at each basis row. -/
def step (d : Fin m → D) (x : Table (Vec m) P) : Table (Vec m) P :=
  ⟨fun v => combine R π x (binaryRows d v)⟩

@[simp] theorem step_zero (d : Fin m → D) : step π R d (0 : Table (Vec m) P) = 0 := by
  unfold step
  simp only [combine_zero]
  rfl

theorem step_lipschitz (hp : Preserves P π) (d : Fin m → D) (x y : Table (Vec m) P) :
    dist (step π R d x) (step π R d y) ≤ 2 * (m : ℝ) * dist x y := by
  refine dist_le fun v => (combine_lipschitz R π hp x y (binaryRows d v)).trans ?_
  have hl : (binaryRows d v).length ≤ m := by
    rw [binaryRows, List.length_map, length_toList]
    simpa only [Fintype.card_fin] using (card_le_univ (univ.filter (fun i => v i ≠ 0)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by norm_num)) dist_nonneg

variable (F : Tuple.Data (Vec m) C B D X G Y)

theorem adjacent (bits : X → Vec m → α → Bool) {δ : ℝ}
    (hδ : 0 ≤ δ) (pred : Predicates F π bits P δ)
    (w z : X) (d : Fin m → D)
    (hbasis : ∀ i j, F.row (d i) j = if i = j then 1 else 0)
    (hpair : ∀ i, usesPair F w z (d i)) :
    dist (step π (rules F) d (⟨bits w⟩ : Table (Vec m) P)) ⟨bits z⟩ ≤ 2 * (m : ℝ) * δ := by
  rw [dist_comm]
  refine dist_le fun v => ?_
  change err P (bits z v) (combine (rules F) π (⟨bits w⟩ : Table (Vec m) P)
    (binaryRows d v)) ≤ _
  rw [combine_extend]
  simpa only [Fintype.card_fin] using binary_adjacent F d π bits P δ hδ pred w z hbasis hpair v

end Step

/-- One chain for the actual word, with a common bound on all edges. The
proof never sums errors over the length of the word. -/
theorem chain [Fintype C] [Fintype B] (F : Tuple.Data (Vec m) C B D X G Y)
    (bits : X → Vec m → α → Bool) {δ : ℝ}
    (hδ : 0 ≤ δ) (pred : Predicates F π bits P δ)
    (word : List S) (idx : List S → X) (d : S → Fin m → D)
    (hbasis : ∀ s i j, F.row (d s i) j = if i = j then 1 else 0)
    (hpair : ∀ s w, s :: w <:+ word → ∀ i, usesPair F (idx w) (idx (s :: w)) (d s i)) :
    Chain (defect (rules F) π) (fun s => step π (rules F) (d s))
      (δ + 2 * (m : ℝ) * δ) (fun w => (⟨bits (idx w)⟩ : Table (Vec m) P)) word := by
  have low (w) := (low_defect π F bits pred (idx w)).trans
    (le_add_of_nonneg_right (show 0 ≤ 2 * (m : ℝ) * δ by positivity))
  induction word with
  | nil => exact low []
  | cons s w ih =>
    exact ⟨⟨low w,low (s::w),
      (adjacent π F bits hδ pred _ _ (d s) (hbasis s) (hpair s w (List.suffix_refl _))).trans
        (le_add_of_nonneg_left hδ)⟩,
      ih (fun t z hz => hpair t z (hz.trans (List.suffix_cons s w)))⟩


end Sec5.Tables
