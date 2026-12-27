import Support.Sec7.TestSelection
import Mathlib.Data.Fintype.Sum

/-!
# Rounded words and completed permutations give simultaneous test selection

The syntax below contains all four shapes of a side in the tuple and adjacent
tests. Each variable slot looks up a word in one shared table. The instance
may depend on the piece, while the conjugating group word is fixed per side.
An action uses the inverse permutation on the input atom. No invariant
measure assumption on the original atom weights is needed.
-/

noncomputable section
open Finset
namespace Sec7.TestBridge
open Slot

variable {α I A J K G T : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype I]
  (E : Resolution α A) (P : Resolution I A) (t : Tr A) (piece : α → I)
  (W : J → A) (U : G → A) (π : G → Equiv.Perm α) (r : ℝ)

/-- 'true' means +1. Multiplication of these signs is Boolean equality. -/
theorem sign_product (b c : α → Bool) :
    E.sign b * E.sign c = E.sign (fun a => b a == c a) := by
  conv_lhs => lhs; unfold Resolution.sign
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  cases hb : b a <;> cases hc : c a <;>
    simp [Resolution.signedAtom, E.mul_sign, hb, hc]

lemma sign_one : E.sign (fun _ => true) = 1 := by
  simp [Resolution.sign, Resolution.signedAtom, E.total]

/-- Inclusion eₐ pᵢ = eₐ implies the two signed sums coincide exactly. -/
lemma lift_piece_sign (hle : ∀ a, E.p a * P.p (piece a) = E.p a) (b : I → Bool) :
    P.sign b = E.sign (fun a => b (piece a)) := by
  calc
    _ = ∑ a, E.p a * P.sign b := by rw [← sum_mul, E.total, one_mul]
    _ = _ := by
      unfold Resolution.sign
      refine sum_congr rfl fun a _ => ?_
      change E.p a * P.sign b = Resolution.signedAtom (E.p a) (b (piece a))
      calc
        _ = E.p a * (P.p (piece a) * P.sign b) := by rw [← mul_assoc, hle]
        _ = _ := by rw [P.mul_sign]; cases b (piece a) <;> simp [Resolution.signedAtom, hle]

/-- Uniform implementation on central signs, with a bound on squared distance. -/
structure Completed : Prop where
  unit : ∀ g, Un (U g)
  inside : ∀ g a, piece (π g a) = piece a
  move : ∀ g s, t.Q (U g * E.sign s -
    E.sign (fun a => s ((π g).symm a)) * U g) ≤ r

omit [Fintype I] in
/-- It suffices to bound the unmatched overlap of each completed permutation. -/
theorem completed_of_overlap [DecidableEq α]
    (hu : ∀ g, Un (U g)) (hi : ∀ g a, piece (π g a) = piece a)
    (ho : ∀ g, 4 * (∑ a, ∑ b, if π g a = b then 0 else E.overlap E t (U g) a b) ≤ r) :
    Completed E t piece U π r := by
  refine ⟨hu, hi, fun g s => ?_⟩
  rw [E.transport, Collision.distanceSq]
  refine le_trans ?_ (ho g)
  rw [sum_comm (f := fun a b => if π g a = b then 0 else E.overlap E t (U g) a b),
    mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [Collision.loss, mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases h : π g a = b
  · subst b
    simp [Collision.sign]
  rw [if_neg h]
  have hn : 0 ≤ E.overlap E t (U g) a b := t.nn _
  unfold Collision.sign
  split <;> split <;> norm_num <;> linarith

omit [Fintype I] in
lemma backwards (hc : Completed E t piece U π r) (g : G) (a : α) :
    piece ((π g).symm a) = piece a := by
  simpa using (hc.inside g ((π g).symm a)).symm

omit [Fintype I] in
/-- The diagonal word selection takes place at the target piece. The actual
source lookup uses the inverse permutation and gives exactly the same choice. -/
lemma conjugate_lookup (hc : Completed E t piece U π r)
    (g : G) (pick : I → K) (v : K → α → Bool) :
    t.Q (E.sign (fun a => v (pick (piece a)) ((π g).symm a)) -
      U g * E.sign (fun a => v (pick (piece a)) a) * star (U g)) ≤ r := by
  have h := hc.move g (fun a => v (pick (piece a)) a)
  simp only [backwards E t piece U π r hc] at h
  rw [← t.un_right (hc.unit g), sub_mul, mul_assoc _ (star (U g)), (hc.unit g).left,
    mul_one, t.Q_sub_swap]
  exact h

lemma piece_comm (hc : Completed E t piece U π r)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a) (g : G) (b : I → Bool) :
    t.Q (bracket (P.sign b) (U g)) ≤ r := by
  rw [bracket, lift_piece_sign E P piece hle, t.Q_sub_swap]
  have h := hc.move g (fun a => b (piece a))
  simp only [backwards E t piece U π r hc] at h
  exact h

lemma piece_comm_star (hc : Completed E t piece U π r)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a) (g : G) (b : I → Bool) :
    t.Q (bracket (P.sign b) (star (U g))) ≤ r := by
  rw [← t.Q_star, bracket, star_sub, star_mul, star_mul, star_star, P.sign_star, t.Q_sub_swap]
  exact piece_comm E P t piece U π r hc hle g b

/-- One shared, predetermined atom-by-word table. -/
def table (j : J) (a : α) : Bool := Resolution.positive t (E.p a) (W j)

lemma table_one (j : J) (h : W j = 1) (a : α) : table E t W j a = true := by
  simp only [table, Resolution.positive, h, mul_one, decide_eq_true_eq]
  exact Extract.trace_nonneg E t a

/-- Inputs for variable slots, derived below from the existing transfer bound. -/
structure Rounded : Prop where
  unit : ∀ j, Un (W j)
  near : ∀ pick : I → J, t.Q (P.block (fun i => W (pick i)) -
    E.sign (fun a => table E t W (pick (piece a)) a)) ≤ r
  leak : ∀ pick : I → J, ∑ i, t.Q (bracket (P.p i) (W (pick i))) ≤ r

theorem rounded_of_transfer {H : Type*} [Fintype H] [Fintype J]
    (g : H → A) (hg : ∀ h, Un (g h)) (w : J → List H) (l : ℕ)
    (hl : ∀ j, (w j).length ≤ l)
    (hstar : ∀ x, t.τ (star x) = t.τ x)
    (he : ∀ a, 0 < E.mass t a) (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (D : A → Prop) (d C : ℝ) (hC : 0 ≤ C) (center : CenterBound E t g D d C)
    (hsign : ∀ b, D (P.sign b)) (hunit : ∀ x, D x → Un x)
    (hcomm : ∀ v, D v → ∀ i, v * P.p i = P.p i * v)
    (ψ : A →+ A) (σ ρ θ : ℝ)
    (initial : ∀ b, cost t g (P.sign b) ≤ θ)
    (close : ∀ v, D v → t.Q (v - ψ v) ≤ σ)
    (smooth : ∀ u, Un u → cost t g (ψ u) ≤ ρ)
    (hleak : 8 * σ + 2 * (l:ℝ)^2 * ρ ≤ r)
    (hbudget :
      (8 * σ + 2 * (l:ℝ)^2 * ρ) +
      2 * (d + C * (8 * θ + 2 * ∑ j, cost t g (word g (w j))) +
        (72 * σ + 4 * (Fintype.card J:ℝ) * (l:ℝ)^2 * ρ)) +
      (∑ j, t.Q (word g (w j) * word g (w j) - 1)) / 2 ≤ r) :
    Rounded E P t piece (fun j => word g (w j)) r := by
  refine ⟨fun j => word_un _ hg _, fun pick => ?_, fun pick => ?_⟩
  · exact (transfer E P t g hstar he piece hle D d C hC center hsign hunit hcomm hg
      ψ σ ρ θ initial close smooth w pick l hl).trans hbudget
  · exact (signed_leakage t g hg P ψ σ ρ (fun b => close _ (hsign b)) smooth
      (fun i => w (pick i)) l (fun i => hl (pick i))).trans hleak

/-- A test instance k selects an entry j from the table. In a product the
two lookups may select different words from the same instance. -/
inductive Side (K J G : Type*) where
  | one
  | read (v : K → J)
  | times (v w : K → J)
  | act (g : G) (v : K → J)

def truth : Side K J G → K → α → Bool
  | .one, _, _ => true
  | .read v, k, a => table E t W (v k) a
  | .times v w, k, a => table E t W (v k) a == table E t W (w k) a
  | .act g v, k, a => table E t W (v k) ((π g).symm a)

def matrix : Side K J G → K → A
  | .one, _ => 1
  | .read v, k => W (v k)
  | .times v w, k => W (v k) * W (w k)
  | .act g v, k => U g * W (v k) * star (U g)

def arity : Side K J G → ℕ
  | .one => 0
  | .read _ => 1
  | .times _ _ => 2
  | .act _ _ => 3

def lookup (pick : I → K) (v : K → J) : Slot K A :=
  ⟨fun k => W (v k), E.sign (fun a => table E t W (v (pick (piece a))) a)⟩

def fixed (x : A) : Slot K A := ⟨fun _ => x, x⟩

def slots (pick : I → K) : Side K J G → List (Slot K A)
  | .one => []
  | .read v => [lookup E t piece W pick v]
  | .times v w => [lookup E t piece W pick v, lookup E t piece W pick w]
  | .act g v => [fixed (U g), lookup E t piece W pick v, fixed (star (U g))]

lemma lookup_good (hw : Rounded E P t piece W r) (pick : I → K) (v : K → J) :
    Good P t pick r (lookup E t piece W pick v) := by
  refine ⟨fun k => hw.unit (v k), E.sign_unitary _, ?_, hw.leak (fun i => v (pick i))⟩
  rw [t.Q_sub_swap]
  exact hw.near (fun i => v (pick i))

lemma slots_good (hw : Rounded E P t piece W r) (hc : Completed E t piece U π r)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (pick : I → K) (s : Side K J G) :
    ∀ z ∈ slots E t piece W U pick s, Good P t pick r z := by
  have hv := lookup_good E P t piece W r hw pick
  intro z hz
  cases s with
  | one => simp [slots] at hz
  | read v =>
    simp only [slots, List.mem_singleton] at hz
    exact hz ▸ hv v
  | times v w =>
    simp [slots] at hz
    rcases hz with rfl | rfl
    · exact hv v
    · exact hv w
  | act g v =>
    simp [slots] at hz
    rcases hz with rfl | rfl | rfl
    · exact fixed_slot P t (U g) (hc.unit g) pick r (piece_comm E P t piece U π r hc hle g)
    · exact hv v
    · have hu : Un (star (U g)) :=
        ⟨by simpa using (hc.unit g).right, by simpa using (hc.unit g).left⟩
      exact fixed_slot P t _ hu pick r (piece_comm_star E P t piece U π r hc hle g)

omit [Fintype I] in
lemma slots_actual (pick : I → K) (s : Side K J G) (k : K) :
    actualProd (slots E t piece W U pick s) k = matrix W U s k := by
  cases s <;> simp [slots, actualProd, lookup, fixed, matrix, mul_assoc]

omit [Fintype I] in
lemma slots_length (pick : I → K) (s : Side K J G) :
    (slots E t piece W U pick s).length = arity s := by
  cases s <;> rfl

omit [Fintype I] in
theorem implementation (hc : Completed E t piece U π r) (hr : 0 ≤ r)
    (pick : I → K) (s : Side K J G) :
    t.Q (E.sign (fun a => truth E t W π s (pick (piece a)) a) -
         repProd (slots E t piece W U pick s)) ≤ r := by
  cases s with
  | one => simpa [truth, slots, repProd, sign_one] using hr
  | read v => simpa [truth, slots, repProd, lookup] using hr
  | times v w => simpa [truth, slots, repProd, lookup, sign_product] using hr
  | act g v =>
    simpa only [truth, slots, repProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, fixed, lookup, mul_assoc] using
      conjugate_lookup E t piece U π r hc g pick (fun k a => table E t W (v k) a)

/-- The only sum over instances is the sum of the squared errors of the
original matrix equations. The remaining error depends only on arities. -/
def budget [Fintype K] (l q : Side K J G) : ℝ :=
  8 * r + 8 * (loss (arity l) + loss (arity q)) * r +
    4 * ∑ k, t.Q (matrix W U l k - matrix W U q k)

lemma budget_nonneg [Fintype K] (hr : 0 ≤ r) (l q : Side K J G) :
    0 ≤ budget t W U r l q := by
  have hn (s : Side K J G) : 0 ≤ loss (arity s) := by
    cases s <;> norm_num [arity, loss]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hr)
    (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hn _) (hn _))) hr))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => t.nn _))

variable [DecidableEq I] [Fintype T] {S : T → Type*} [∀ u, Fintype (S u)]

/-- Simultaneous selection directly from one rounded word table, the
completed permutations, a flip and an excluded set. The conclusion uses
the inverse-permutation truth table of each original, unassembled test. -/
theorem select (hw : Rounded E P t piece W r) (hc : Completed E t piece U π r)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 256)
    (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (top : J) (j : A) (hj : Un j) (hflip : t.Q (j * W top * star j + W top) ≤ 1 / 64)
    (bad : Finset I) (hbad : (∑ i ∈ bad, t.τ (P.p i)) ≤ 1 / 8)
    (L R : ∀ u, Side (S u) J G) :
    ∃ i, i ∉ bad ∧ 0 < t.τ (P.p i) ∧
      1 / 4 ≤ Extract.conditional E P t piece (table E t W top) i ∧
      ∀ u k, Extract.conditional E P t piece
        (fun a => decide (truth E t W π (L u) k a = truth E t W π (R u) k a)) i ≤
        2 * ∑ v, budget t W U r (L v) (R v) := by
  refine Extract.from_products P t E piece hstar hone hle (W top) j hj (table E t W top)
    hflip ((hw.near (fun _ => top)).trans hr') bad hbad
    (fun u => truth E t W π (L u)) (fun u => truth E t W π (R u))
    (fun u => budget t W U r (L u) (R u)) (fun u => budget_nonneg t W U r hr _ _) ?_
  intro u pick
  refine ⟨slots E t piece W U pick (L u), slots E t piece W U pick (R u), r,
    slots_good E P t piece W U π r hw hc hle pick _,
    slots_good E P t piece W U π r hw hc hle pick _, ?_⟩
  simp only [slots_actual, slots_length, budget]
  have h₁ := implementation E t piece W U π r hc hr pick (L u)
  have h₂ := implementation E t piece W U π r hc hr pick (R u)
  linarith only [h₁, h₂]


end Sec7.TestBridge

namespace Sec7.TestBridge.Tuple

/-!
X indexes suffixes and V indexes vector labels. C, B and D index constant
group elements, the listed stabilizer generators, and adjacent equation
types (one letter and one basis position). An element of Y d specifies a
suffix pair for the adjacent type d. The combinatorics of these finite lists
are parameters. All four families of equations are checked on the same piece.
-/

abbrev Index (V C B D : Type) := (V × V) ⊕ (C × V) ⊕ B ⊕ D

variable {V C B D X G : Type} {Y : D → Type}

def Instances (X : Type) (Y : D → Type) : Index V C B D → Type
  | .inl _ => X
  | .inr (.inl _) => X
  | .inr (.inr (.inl _)) => X
  | .inr (.inr (.inr d)) => Y d

instance [Fintype X] [∀ d, Fintype (Y d)] (u : Index V C B D) :
    Fintype (Instances X Y u) := by
  rcases u with _ | _ | _ | d
  · exact (inferInstance : Fintype X)
  · exact (inferInstance : Fintype X)
  · exact (inferInstance : Fintype X)
  · exact (inferInstance : Fintype (Y d))

structure Data (V C B D X G : Type) (Y : D → Type) where
  first : V
  constant : C → G
  action : C → V → V
  stab : B → G
  root : D → G
  row : D → V
  col : D → V
  before : ∀ d, Y d → X
  after : ∀ d, Y d → X

variable (F : Data V C B D X G Y)

def lhs [Add V] : (u : Index V C B D) → Side (Instances X Y u) (X × V) G
  | .inl (v,z) => .read (fun w => (w, v + z))
  | .inr (.inl (c,v)) => .act (F.constant c) (fun w => (w,v))
  | .inr (.inr (.inl s)) => .act (F.stab s) (fun w => (w,F.first))
  | .inr (.inr (.inr d)) => .act (F.root d) (fun k => (F.before d k,F.col d))

def rhs : (u : Index V C B D) → Side (Instances X Y u) (X × V) G
  | .inl (v,z) => .times (fun w => (w,v)) (fun w => (w,z))
  | .inr (.inl (c,v)) => .read (fun w => (w,F.action c v))
  | .inr (.inr (.inl _)) => .read (fun w => (w,F.first))
  | .inr (.inr (.inr d)) => .times (fun k => (F.after d k,F.row d))
      (fun k => (F.before d k,F.col d))

lemma decode_equal (a b : Bool) : decide ((!a) = (!b)) = decide (a = b) := by
  cases a <;> cases b <;> rfl

lemma decode_add (a b c : Bool) :
    decide ((!a) = Bool.xor (!b) (!c)) = decide (a = (b == c)) := by
  cases a <;> cases b <;> cases c <;> rfl

variable {α I A : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype V] [Fintype C] [Fintype B] [Fintype D] [∀ d, Fintype (Y d)]
  [Add V] [Zero V]
  (E : Resolution α A) (P : Resolution I A) (t : Tr A) (piece : α → I)
  (W : X × V → A) (U : G → A) (π : G → Equiv.Perm α) (r : ℝ)

/-- All tuple predicates and all adjacent basis equations in bit notation.
The top label has conditional support at least 1/4, and the zero label is
identically false. The error bound sums over types only, with the sum over
suffixes inside each budget applying solely to the original matrix errors. -/
theorem select_tuple
    (hw : Rounded E P t piece W r) (hc : Completed E t piece U π r)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 256)
    (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (hzero : ∀ w, W (w,0) = 1)
    (full : X) (j : A) (hj : Un j)
    (hflip : t.Q (j * W (full,F.first) * star j + W (full,F.first)) ≤ 1 / 64)
    (bad : Finset I) (hbad : (∑ i ∈ bad, t.τ (P.p i)) ≤ 1 / 8) :
    let bit := fun w v a => !(table E t W (w,v) a)
    let δ := 2 * ∑ u, budget t W U r (lhs F u) (rhs F u)
    ∃ i, i ∉ bad ∧ 0 < t.τ (P.p i) ∧
      1 / 4 ≤ Extract.conditional E P t piece (table E t W (full,F.first)) i ∧
      (∀ w a, bit w 0 a = false) ∧
      (∀ w v z, Extract.conditional E P t piece (fun a =>
        decide (bit w (v+z) a = Bool.xor (bit w v a) (bit w z a))) i ≤ δ) ∧
      (∀ w c v, Extract.conditional E P t piece (fun a =>
        decide (bit w v ((π (F.constant c)).symm a) = bit w (F.action c v) a)) i ≤ δ) ∧
      (∀ w s, Extract.conditional E P t piece (fun a =>
        decide (bit w F.first ((π (F.stab s)).symm a) = bit w F.first a)) i ≤ δ) ∧
      (∀ d k, Extract.conditional E P t piece (fun a =>
        decide (bit (F.before d k) (F.col d) ((π (F.root d)).symm a) =
          Bool.xor (bit (F.after d k) (F.row d) a) (bit (F.before d k) (F.col d) a))) i ≤ δ) := by
  intro bit δ
  obtain ⟨i,hi,hp,hs,hall⟩ := select E P t piece W U π r hw hc hr hr' hstar hone hle
    (full,F.first) j hj hflip bad hbad (lhs F) (rhs F)
  refine ⟨i, hi, hp, hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro w a
    simp only [bit, table_one E t W _ (hzero w), Bool.not_true]
  · intro w v z
    simp only [bit, decode_add]
    exact hall (.inl (v,z)) w
  · intro w c v
    simp only [bit, decode_equal]
    exact hall (.inr (.inl (c,v))) w
  · intro w s
    simp only [bit, decode_equal]
    exact hall (.inr (.inr (.inl s))) w
  · intro d k
    simp only [bit, decode_add]
    exact hall (.inr (.inr (.inr d))) k


end Sec7.TestBridge.Tuple

namespace Sec7.TestBridge

variable {α I A H G : Type*} [Ring A] [StarRing A] [Fintype α]
  (E : Resolution α A) (t : Tr A) (piece : α → I)
  (U : G → A) (π : G → Equiv.Perm α) (r : ℝ)

/-- The first letter acts last, as in matrix products on column vectors. -/
def permWord : List G → Equiv.Perm α
  | [] => Equiv.refl α
  | g :: w => (permWord w).trans (π g)

lemma word_inside (hc : Completed E t piece U π r) (w : List G) (a : α) :
    piece (permWord π w a) = piece a := by
  induction w with
  | nil => rfl
  | cons g w ih => exact (hc.inside g _).trans ih

/-- Uniform implementation for fixed words follows from the generator
estimates. The loss factor is the square of the word length. -/
theorem word_move (hc : Completed E t piece U π r) (w : List G) (s : α → Bool) :
    t.Q (word U w * E.sign s - E.sign (fun a => s ((permWord π w).symm a)) * word U w)
      ≤ (w.length:ℝ)^2 * r := by
  induction w with
  | nil => simp [permWord]
  | cons g w ih =>
    by_cases hw : w = []
    · subst w
      simpa [permWord] using hc.move g s
    let v (a : α) := s ((permWord π w).symm a)
    let y := E.sign (fun a => v ((π g).symm a))
    have splitEq :
        word U (g :: w) * E.sign s -
          E.sign (fun a => s ((permWord π (g :: w)).symm a)) * word U (g :: w) =
        (U g * E.sign v - y * U g) * word U w +
          U g * (word U w * E.sign s - E.sign v * word U w) := by
      change U g * word U w * E.sign s - y * (U g * word U w) = _
      noncomm_ring
    have hk : (0:ℝ) < w.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hw)
    rw [splitEq, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_left _ hk
    refine (t.weighted _ _ w.length).trans ?_
    rw [t.un_right (word_un U hc.unit w), t.un_left (hc.unit g)]
    calc
      _ ≤ ((w.length:ℝ)+1) * ((w.length:ℝ) * r + (w.length:ℝ)^2 * r) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hc.move g v) hk.le) ih)
          (add_nonneg hk.le zero_le_one)
      _ = _ := by ring

theorem completed_words (hc : Completed E t piece U π r)
    (w : H → List G) (R : ℝ) (bound : ∀ h, ((w h).length:ℝ)^2 * r ≤ R) :
    Completed E t piece (fun h => word U (w h)) (fun h => permWord π (w h)) R :=
  ⟨fun h => word_un U hc.unit (w h), fun h => word_inside E t piece U π r hc (w h),
   fun h s => (word_move E t piece U π r hc (w h) s).trans (bound h)⟩

/-- For a relator word, the generator estimate and the matrix relator error
also bound the original trace weight of its moved atoms. -/
theorem relator_mass [DecidableEq α] (hc : Completed E t piece U π r) (w : List G) :
    (∑ a, if permWord π w a = a then 0 else t.τ (E.p a)) ≤
      2 * (w.length:ℝ)^2 * r + 8 * t.Q (word U w - 1) := by
  let p := permWord π w
  let u := word U w
  let d a := E.p a - E.p (p a)
  have hs (s : α → Bool) :
      (∑ a, signed d s a) = E.sign s - E.sign (fun a => s (p.symm a)) := by
    have hh : E.sign (fun a => s (p.symm a)) =
        ∑ a, Resolution.signedAtom (E.p (p a)) (s a) := by
      unfold Resolution.sign
      rw [← Equiv.sum_comp p (fun a => Resolution.signedAtom (E.p a) (s (p.symm a)))]
      simp only [Equiv.symm_apply_apply]
    rw [hh, Resolution.sign, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    cases h : s a <;> simp [signed, d, Resolution.signedAtom, h, neg_sub]
    abel
  have hsum : (∑ a, t.Q (d a)) ≤ 2 * (w.length:ℝ)^2 * r + 8 * t.Q (u - 1) := by
    apply from_signs t.Q t.Q_zero t.para d
    intro s
    let b := E.sign s
    let c := E.sign (fun a => s (p.symm a))
    have hmove : t.Q (u*b - c*u) ≤ (w.length:ℝ)^2 * r := word_move E t piece U π r hc w s
    have hsplit : b - c = (u*b - c*u) + (c*(u-1) - (u-1)*b) := by noncomm_ring
    rw [hs, hsplit]
    refine (t.plus _ _).trans ?_
    have hm := t.minus (c*(u-1)) ((u-1)*b)
    rw [t.un_left (E.sign_unitary _), t.un_right (E.sign_unitary _)] at hm
    linarith only [hm, hmove]
  refine le_trans ?_ hsum
  refine sum_le_sum fun a _ => ?_
  change (if p a = a then 0 else t.τ (E.p a)) ≤ t.Q (d a)
  split
  · exact t.nn _
  · rename_i h
    have hp := t.proj_left (E.proj a) (d a)
    rw [show E.p a * d a = E.p a by
      rw [show d a = E.p a - E.p (p a) from rfl, mul_sub,
        (E.proj a).sq, E.orth _ _ (Ne.symm h), sub_zero]] at hp
    simpa only [Tr.Q, (E.proj a).symm, (E.proj a).sq] using hp


end Sec7.TestBridge
