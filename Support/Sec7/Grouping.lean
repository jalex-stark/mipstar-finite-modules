import Support.Sec7.Normalize
import Support.Sec7.AllLabels

/-!
# Grouping central atoms and charging edits to the bin construction

The grouping may have arbitrary cardinality, including unused indices.
The estimate charges changed source atoms with their bin-mean mass.
-/
noncomputable section
open Finset
namespace Sec7.Grouping
open TestBridge

variable {A α I G : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype I]
  [DecidableEq I] (E : Resolution α A) (piece : α → I)

def lump (i : I) := ∑ a ∈ Counting.fiber piece i, E.p a

omit [Fintype I] in
lemma atom_lump (a : α) (i : I) : E.p a * lump E piece i =
    if piece a = i then E.p a else 0 := by
  classical
  unfold lump
  rw [mul_sum]
  by_cases h : piece a = i
  · rw [if_pos h, sum_eq_single_of_mem a ((Counting.mem_fiber piece _ _).mpr h)]
    · exact (E.proj a).sq
    · exact fun b _ hb => E.orth a b (Ne.symm hb)
  · rw [if_neg h]
    refine sum_eq_zero fun b hb => E.orth a b ?_
    intro he
    subst b
    exact h ((Counting.mem_fiber piece _ _).mp hb)

omit [Fintype I] in
lemma lump_mul (i j : I) : lump E piece i * lump E piece j =
    if i = j then lump E piece i else 0 := by
  calc
    _ = ∑ a ∈ Counting.fiber piece i, E.p a * lump E piece j := sum_mul _ _ _
    _ = ∑ a ∈ Counting.fiber piece i, if i = j then E.p a else 0 := by
      exact sum_congr rfl fun a ha => by rw [atom_lump, (Counting.mem_fiber piece _ _).mp ha]
    _ = _ := by by_cases h : i = j <;> simp [h, lump]

/-- A concrete partition of unity from any map on the atom indices. -/
def pieces : Resolution I A where
  p := lump E piece
  proj := by
    intro i
    constructor
    · simp only [lump, star_sum, fun a => (E.proj a).symm]
    · simp only [lump_mul, ↓reduceIte]
  orth := by intro i j h; rw [lump_mul, if_neg h]
  total := by
    simp only [lump, Counting.fiber, sum_filter]
    rw [sum_comm]
    simp [E.total]

theorem inclusion (a : α) : E.p a * (pieces E piece).p (piece a) = E.p a := by
  change E.p a * lump E piece (piece a) = _
  rw [atom_lump, if_pos rfl]

lemma mass_sum (t : Tr A) (i : I) :
    t.τ ((pieces E piece).p i) = ∑ a ∈ Counting.fiber piece i, E.mass t a := by
  simp only [pieces, lump, Resolution.mass, map_sum]

section Matrix
open Geometry
variable {n S J : Type*} [Fintype n] [DecidableEq n] [Fintype S] [Fintype J]
  (B : StarSubalgebra ℂ (Matrix n n ℂ)) (F : Resolution α (Matrix n n ℂ))
local notation "M" => Matrix n n ℂ
local notation "T" => matrixTrace n

theorem piece_center (ha : Atoms B F) (i : I) :
    (pieces F piece).p i ∈ centerAlg B := by
  change (∑ a ∈ Counting.fiber piece i, F.p a) ∈ centerAlg B
  exact sum_mem fun a _ => mem_center B (ha.mem a) (ha.central a)

theorem piece_sign (ha : Atoms B F) (b : I → Bool) :
    units B ((pieces F piece).sign b) := by
  rw [lift_piece_sign F _ piece (inclusion F piece)]
  exact sign_inside B F ha _

/-- The grouping instantiates every piece-dependent input of the transfer
bound. The smoothing estimates are required only on the original algebra. -/
theorem rounded [Nonempty n] (ha : Atoms B F)
    (g : S → M) (hg : ∀ s, Un (g s)) (w : J → List S) (l : ℕ)
    (hl : ∀ j, (w j).length ≤ l)
    (C : ℝ) (hC : 0 ≤ C) (ψ : M →+ M) (σ ρ θ r : ℝ)
    (init : ∀ v, units B v → cost T g v ≤ θ)
    (close : ∀ v, units B v → (matrixTrace n).Q (v - ψ v) ≤ σ)
    (smooth : ∀ u, Un u → cost T g (ψ u) ≤ ρ)
    (hleak : 8 * σ + 2 * (l:ℝ)^2 * ρ ≤ r)
    (hbudget :
      (8 * σ + 2 * (l:ℝ)^2 * ρ) +
      2 * (slack B g C + C * (8 * θ + 2 * ∑ j, cost T g (word g (w j))) +
        (72 * σ + 4 * (Fintype.card J:ℝ) * (l:ℝ)^2 * ρ)) +
      (∑ j, (matrixTrace n).Q (word g (w j) * word g (w j) - 1)) / 2 ≤ r) :
    Rounded F (pieces F piece) T piece (fun j => word g (w j)) r := by
  exact rounded_of_transfer F _ T piece r g hg w l hl (matrixTrace_star n)
    ha.pos (inclusion F piece) (units B) (slack B g C) C hC
    (center_bound B F ha g _ _ (approximation_slack B g C hC))
    (piece_sign piece B F ha) (fun _ hu => hu.2)
    (fun v hv i => center_comm B (piece_center piece B F ha i) v hv.1)
    ψ σ ρ θ (fun b => init _ (piece_sign piece B F ha b)) close smooth hleak hbudget

end Matrix

variable [Fintype G] [DecidableEq α] (t : Tr A) (u : G → A)
  (σ τ : G → Equiv.Perm α)

/-- The generator count is inside the weighted sum over sources. -/
def editCost (ν : α → ℝ) :=
  ∑ x, ν x * ∑ g, if τ g x = σ g x then (0:ℝ) else 1

/-- Each changed row loses at most its original marginal. This avoids
any invariance assumption on the original trace weights. -/
theorem missed_edit (hu : ∀ g, Un (u g)) (ν : α → ℝ) (R : ℝ)
    (hd : ∀ x, E.mass t x ≤ R * ν x) :
    Bins.missed (fun g => E.overlap E t (u g)) τ ≤
      Bins.missed (fun g => E.overlap E t (u g)) σ + R * editCost σ τ ν := by
  unfold Bins.missed editCost
  rw [sum_comm, sum_comm (f := fun g x =>
    ∑ y, if σ g x = y then 0 else E.overlap E t (u g) x y), mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases h : τ g x = σ g x
  · simp [h]
  rw [if_neg h, mul_one]
  have hm : 0 ≤ ∑ y, if σ g x = y then 0 else E.overlap E t (u g) x y := by
    refine sum_nonneg fun y _ => ?_
    split
    · exact le_rfl
    · exact t.nn _
  refine le_trans ?_ (le_add_of_nonneg_left hm)
  refine le_trans ?_ (hd x)
  rw [← E.rows E t (u g) (hu g) x]
  refine sum_le_sum fun y _ => ?_
  split
  · exact t.nn _
  · exact le_rfl

def binMean (width shift : ℝ) :=
  Bins.mean (Bins.grid (E.mass t) width shift) (E.mass t)

omit [Fintype I] [DecidableEq I] in
/-- Uniform completion for both formal directions. No factor depends on the
number of bins, the number of pieces or the number of sign assignments. -/
theorem completed (hu : ∀ g, Un (u g)) (width shift r δ : ℝ)
    (hbin : BinTransport.Realization E t u width r shift σ)
    (inside : ∀ g a, piece (τ g a) = piece a)
    (hedit : editCost σ τ (binMean E t width shift) ≤ δ) :
    Completed E t piece (BinTransport.letters u) (BinTransport.permutations τ)
      (4 * (r + Real.exp width * δ)) := by
  have hmiss := (missed_edit E t u σ τ hu (binMean E t width shift)
    (Real.exp width) (fun x => (hbin.distortion x).2)).trans
    (add_le_add hbin.missed (mul_le_mul_of_nonneg_left hedit (Real.exp_pos width).le))
  have hgen := BinTransport.realizeAll E t u τ _ hmiss
  refine ⟨BinTransport.lettersUn u hu, ?_, ?_⟩
  · intro g a
    cases g with
    | inl g => exact inside g a
    | inr g => simpa using (inside g ((τ g).symm a)).symm
  · intro g
    cases g with
    | inl g => exact hgen g
    | inr g => exact BinTransport.inverse E t _ _ _ (hgen g)


end Sec7.Grouping

namespace Sec7.Grouping
open TestBridge
variable {A α I G L : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype G]
  [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [DecidableEq α]
  (E : Resolution α A) (piece : α → I) (t : Tr A) (u : G → A)
  (σ τ : G → Equiv.Perm α)

/-- The inner sum is the edit count of Complete.edits on the indicated set.
A cell can be either a piece or an entire bin. The cell labels can include
unused values. Forward changes are bounded by changes of formal letters. -/
theorem edit_from_cells (cell : α → L) (m : L → ℝ) (ν : α → ℝ)
    (hm : ∀ x, m (cell x) = ν x) (hn : ∀ x, 0 ≤ ν x) :
    editCost σ τ ν ≤ ∑ i, m i * ∑ x ∈ Counting.fiber cell i, ∑ g,
      if BinTransport.permutations τ g x = BinTransport.permutations σ g x
        then (0:ℝ) else 1 := by
  let z x (g : G ⊕ G) :=
    if BinTransport.permutations τ g x = BinTransport.permutations σ g x then (0:ℝ) else 1
  calc
    _ ≤ ∑ x, ν x * ∑ g, z x g := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hn x)
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (sum_nonneg fun g _ => by unfold z; split <;> norm_num)
    _ = ∑ i, m i * ∑ x ∈ Counting.fiber cell i, ∑ g, z x g := by
      simp only [Counting.fiber, sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm (f := fun i x => if cell x = i then _ else _)]
      simp [hm]

omit [DecidableEq α] in
/-- Convert excluded mass from the bin means to the exact matrix weights. -/
theorem excluded_mass (ν : α → ℝ) (R : ℝ) (h : ∀ a, E.mass t a ≤ R * ν a)
    (bad : Finset I) :
    (∑ i ∈ bad, t.τ ((pieces E piece).p i)) ≤
      R * ∑ i ∈ bad, ∑ a ∈ Counting.fiber piece i, ν a := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mass_sum, mul_sum]
  exact sum_le_sum fun a _ => h a

omit [Fintype I] [DecidableEq I] [DecidableEq α] in
theorem piece_ratio (he : ∀ x, 0 < E.mass t x) (width shift : ℝ) (hw : 0 < width)
    (refineGrid : ∀ a b, piece a = piece b →
      Bins.grid (E.mass t) width shift a = Bins.grid (E.mass t) width shift b) :
    ∀ a b, piece a = piece b → t.τ (E.p a) ≤ Real.exp width * t.τ (E.p b) :=
  fun a b h => Bins.grid_ratio _ he _ _ hw a b (refineGrid a b h)

omit [Fintype I] [DecidableEq I] in
/-- A family of fixed conjugating words, including formal inverse letters,
can be used directly in the tuple and adjacent tests. -/
theorem completed_conjugations {K : Type*} (hu : ∀ g, Un (u g))
    (width shift r δ : ℝ) (hbin : BinTransport.Realization E t u width r shift σ)
    (inside : ∀ g a, piece (τ g a) = piece a)
    (hedit : editCost σ τ (binMean E t width shift) ≤ δ)
    (w : K → List (G ⊕ G)) (R : ℝ)
    (bound : ∀ k, ((w k).length:ℝ)^2 * (4 * (r + Real.exp width * δ)) ≤ R) :
    Completed E t piece (fun k => word (BinTransport.letters u) (w k))
      (fun k => TestBridge.permWord (BinTransport.permutations τ) (w k)) R :=
  completed_words E t piece _ _ _ (completed E piece t u σ τ hu width shift r δ
    hbin inside hedit) w R bound


end Sec7.Grouping

namespace Sec7.Grouping
open Geometry TestBridge

variable {n α S G : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype α] [DecidableEq α] [Nonempty α] [Fintype S] [Fintype G]
  (B : StarSubalgebra ℂ (Matrix n n ℂ)) (E : Resolution α (Matrix n n ℂ))
local notation "M" => Matrix n n ℂ
local notation "T" => matrixTrace n

/-- Choose the bin action once, before seeing the eventual partition,
the completed action or the adaptive sign assignment. The actual weighted
source edit cost enters directly, without an assumed sign error. -/
theorem from_normalization (I : Type*) (ha : Atoms B E)
    (g : S → M) (hg : ∀ s, Un (g s)) (u : G → M) (hu : ∀ i, Un (u i))
    (C θ ε : ℝ) (hC : 0 ≤ C) (init : ∀ x, units B x → cost T g x ≤ θ)
    (l : ℕ) (forward : ∀ i, Normalizes g (u i) l ε)
    (back : ∀ i, Normalizes g (star (u i)) l ε) (width : ℝ) (hw : 0 < width) :
    let e := fun _ : G => 10 * (slack B g C + C * normalCost S l ε θ)
    let r := BinTransport.budget e e width
    ∃ (shift : ℝ) (σ : G → Equiv.Perm α),
      BinTransport.Realization E T u width r shift σ ∧
      ∀ (piece : α → I) (τ : G → Equiv.Perm α), (∀ g x, piece (τ g x) = piece x) →
        Completed E T piece (BinTransport.letters u) (BinTransport.permutations τ)
          (4 * (r + Real.exp width * editCost σ τ (binMean E T width shift))) := by
  intro e r
  obtain ⟨shift, σ, hbin⟩ :=
    normalized_permutations B E g ha hg u hu C θ ε hC init l forward back width hw
  exact ⟨shift, σ, hbin, fun piece τ hi =>
    completed E piece T u σ τ hu width shift r _ hbin hi le_rfl⟩


end Sec7.Grouping
