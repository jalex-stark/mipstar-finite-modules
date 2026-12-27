import Support.Sec7.BinTransport
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Nonempty grid cells as finite permutation models

We split the original atom type into precisely the inhabited grid fibers.
Transport on a fiber is a literal restriction, with a separate identity
for the formal inverse letters. Counts are unnormalized natural numbers,
so a single per-bin bound works even for bins of negligible probability.
The mass and relator bounds at the end supply the inputs of Across.weighted.
-/

noncomputable section
namespace Sec7.Cells
open Finset BinTransport

variable {α S Λ : Type*} [Fintype α] (bin : α → ℤ)

/-- Exactly the grid cells that occur. -/
abbrev Index := ↥(univ.image bin)

def tag (a : α) : Index bin := ⟨bin a, mem_image_of_mem bin (mem_univ a)⟩

abbrev Fiber (i : Index bin) := {a : α // tag bin a = i}

theorem inhabited (i : Index bin) : Nonempty (Fiber bin i) := by
  obtain ⟨a,_,ha⟩ := mem_image.mp i.property
  exact ⟨⟨a, Subtype.ext ha⟩⟩

/-- Identification for pasting the completed bin actions back onto atoms. -/
def splitBins : α ≃ Σ i : Index bin, Fiber bin i := (Equiv.sigmaFiberEquiv (tag bin)).symm

@[simp] lemma split_inv (i : Index bin) (a : Fiber bin i) :
    (splitBins bin).symm ⟨i,a⟩ = a.val := rfl

theorem fiber_sum (f : α → ℝ) :
    (∑ x, f x) = ∑ i : Index bin, ∑ a : Fiber bin i, f a.val := by
  rw [← (splitBins bin).symm.bijective.sum_comp, Fintype.sum_sigma]
  rfl

theorem same_bin {i : Index bin} (x y : Fiber bin i) : bin x.val = bin y.val :=
  congrArg Subtype.val (x.property.trans y.property.symm)

def cellMass (w : α → ℝ) (i : Index bin) : ℝ :=
  Bins.mean bin w (Classical.choice (inhabited bin i)).val

theorem mass_at (w : α → ℝ) (i : Index bin) (a : Fiber bin i) :
    cellMass bin w i = Bins.mean bin w a.val :=
  Bins.mean_eq bin w (same_bin bin _ a)

theorem mass_nonneg (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (i : Index bin) :
    0 ≤ cellMass bin w i := by
  unfold cellMass Bins.mean
  exact div_nonneg (sum_nonneg fun a _ => hw a) (Nat.cast_nonneg _)

theorem total_mass (w : α → ℝ) :
    (∑ i : Index bin, cellMass bin w i * (Fintype.card (Fiber bin i) : ℝ)) =
      ∑ a, w a := by
  rw [← Bins.mean_sum bin w, fiber_sum bin]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mass_at bin w i, sum_const, card_univ, nsmul_eq_mul, mul_comm]

variable (σ : S → Equiv.Perm α)

/-- Restrictions have both directions on the same nonempty fiber. -/
def restrict (inside : ∀ s x, bin (σ s x) = bin x)
    (i : Index bin) (s : S) : Equiv.Perm (Fiber bin i) where
  toFun x := ⟨σ s x.val, (show tag bin (σ s x.val) = tag bin x.val from
    Subtype.ext (inside s _)).trans x.property⟩
  invFun x := ⟨(σ s).symm x.val, (show tag bin ((σ s).symm x.val) = tag bin x.val from
    Subtype.ext (by simpa [tag] using (inside s ((σ s).symm x.val)).symm)).trans x.property⟩
  left_inv x := Subtype.ext ((σ s).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((σ s).apply_symm_apply x.val)

variable (inside : ∀ s x, bin (σ s x) = bin x)

/-- The left side is the defining expression of Across.glue. -/
theorem glue_restrict (s : S) :
    ((splitBins bin).trans
      (Equiv.sigmaCongrRight fun i => restrict bin σ inside i s)).trans
        (splitBins bin).symm = σ s := by
  ext x
  rfl

theorem letter_val (i : Index bin) (s : S ⊕ S) (a : Fiber bin i) :
    (permutations (restrict bin σ inside i) s a).val = permutations σ s a.val := by
  cases s <;> rfl

theorem word_val (i : Index bin) (w : List (S ⊕ S)) (a : Fiber bin i) :
    (permWord (restrict bin σ inside i) w a).val = permWord σ w a.val := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    exact (letter_val bin σ inside i s _).trans (congrArg (permutations σ s) ih)

/-- Raw words and presented free-group relators use the same order. -/
def raw : List (S ⊕ S) → FreeGroup S
  | [] => 1
  | .inl s :: w => FreeGroup.of s * raw w
  | .inr s :: w => (FreeGroup.of s)⁻¹ * raw w

omit [Fintype α] in
theorem lift_raw (w : List (S ⊕ S)) : FreeGroup.lift σ (raw w) = permWord σ w := by
  induction w with
  | nil => rw [raw, map_one]; rfl
  | cons s w ih =>
    cases s with
    | inl g => rw [raw, map_mul, FreeGroup.lift_apply_of, ih]; rfl
    | inr g => rw [raw, map_mul, map_inv, FreeGroup.lift_apply_of, ih]; rfl

variable [DecidableEq α]

def count (p : Equiv.Perm α) : ℕ := (univ.filter (fun a => p a ≠ a)).card

/-- Exact disintegration for one signed word. The weight used on the right
is the mean of the original atom weights in each bin. -/
theorem moved_sum (w : α → ℝ) (v : List (S ⊕ S)) :
    (∑ i : Index bin, cellMass bin w i * (count (permWord (restrict bin σ inside i) v) : ℝ)) =
      moved (Bins.mean bin w) (permWord σ v) := by
  unfold moved
  rw [fiber_sum bin]
  refine sum_congr rfl fun i _ => ?_
  let p := permWord (restrict bin σ inside i) v
  have hh : cellMass bin w i * (count p : ℝ) =
      ∑ _ ∈ univ.filter (fun a => p a ≠ a), cellMass bin w i := by
    rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [hh, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have he : p a = a ↔ permWord σ v a.val = a.val := by
    rw [← word_val bin σ inside i v a]
    exact Subtype.ext_iff
  rw [mass_at bin w i a]
  simp only [ne_eq, he, ite_not]

variable [Fintype Λ] (rel : Λ → List (S ⊕ S))

/-- One natural-number error for the whole presentation on a bin. -/
def error := ∑ l, count (permWord σ (rel l))

theorem error_bounds (v : FreeGroup S) (hv : v ∈ Set.range (fun l => raw (rel l))) :
    (univ.filter (fun a => FreeGroup.lift σ v a ≠ (1 : Equiv.Perm α) a)).card ≤
      error σ rel := by
  obtain ⟨l,rfl⟩ := hv
  rw [lift_raw]
  exact single_le_sum (f := fun k => count (permWord σ (rel k)))
    (fun _ _ => Nat.zero_le _) (mem_univ l)

theorem error_sum (w : α → ℝ) :
    (∑ i : Index bin, cellMass bin w i * (error (restrict bin σ inside i) rel : ℝ)) =
      ∑ l, moved (Bins.mean bin w) (permWord σ (rel l)) := by
  simp only [error, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => moved_sum bin σ inside w (rel l)

variable {A : Type*} [Ring A] [StarRing A] [Fintype S]
  (E : Resolution α A) (t : Tr A) (u : S → A)

/-- All the scalar and relator inputs to Across.weighted from one
Realization. Its remaining partition hypothesis is local to each fiber. -/
theorem weighted_inputs (width r shift : ℝ) (hone : t.τ 1 = 1)
    (h : Realization E t u width r shift σ) :
    let c := Bins.grid (E.mass t) width shift
    let m := cellMass c (E.mass t)
    let ψ := restrict c σ h.bins
    (∀ i : Index c, Nonempty (Fiber c i)) ∧
    (∀ i, 0 ≤ m i) ∧
    (∑ i, m i * (Fintype.card (Fiber c i) : ℝ)) = 1 ∧
    (∀ i (x : Fiber c i), E.mass t ((splitBins c).symm ⟨i,x⟩) ≤ Real.exp width * m i) ∧
    (∀ i (x : Fiber c i), m i ≤ Real.exp width * E.mass t ((splitBins c).symm ⟨i,x⟩)) ∧
    (∑ i, m i * (error (ψ i) rel : ℝ)) ≤
      ∑ l, Real.exp width * (((rel l).length : ℝ)^2 * (4*r) +
        4 * t.Q (word (letters u) (rel l) - 1)) := by
  intro c m ψ
  have hn (a : α) : 0 ≤ E.mass t a := by
    simpa only [Resolution.mass, Tr.Q, (E.proj a).symm, (E.proj a).sq] using t.nn (E.p a)
  refine ⟨inhabited c, mass_nonneg c _ hn, ?_, ?_, ?_, ?_⟩
  · unfold m
    rw [total_mass]
    simp only [Resolution.mass, ← map_sum, E.total, hone]
  · intro i x
    rw [show m i = Bins.mean c (E.mass t) x.val from mass_at c _ i x]
    exact (h.distortion x.val).2
  · intro i x
    rw [show m i = Bins.mean c (E.mass t) x.val from mass_at c _ i x]
    exact (h.distortion x.val).1
  · unfold m ψ
    rw [error_sum]
    exact sum_le_sum fun l _ => h.meanMoved (rel l)


end Sec7.Cells

namespace Sec7.Cells
open Finset BinTransport
variable {α S : Type*}

/-- The signed list of generators is symmetric with the formal swap. -/
def generator : S ⊕ S → FreeGroup S := Sum.elim FreeGroup.of (fun s => (FreeGroup.of s)⁻¹)

theorem generator_inv (s : S ⊕ S) :
    generator ((Equiv.sumComm S S) s) = (generator s)⁻¹ := by
  cases s <;> simp [generator]

theorem generator_action (σ : S → Equiv.Perm α) (s : S ⊕ S) :
    FreeGroup.lift σ (generator s) = permutations σ s := by
  cases s <;> simp [generator, permutations]
  rfl

/-- The adjacency used by LocalGap.full_partition is the one in Across.weighted. -/
theorem adjacency [DecidableEq α] [Fintype S] (σ : S → Equiv.Perm α) (x y : α) :
    (∑ s, if FreeGroup.lift σ (generator s) x = y then (1 : ℝ) else 0) =
    ∑ s, if permutations σ s x = y then (1 : ℝ) else 0 := by
  simp only [generator_action]

end Sec7.Cells
