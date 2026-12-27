import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The finite peeling step in Section 7

The starting set X can be a proper subset of the ambient bin. Boundaries are always
computed in the original bin. Improved cuts U can meet points removed earlier.
The induction charges outgoing crossings to the current cut and the outer boundary
of X, with no factor depending on the number of pieces.
-/

noncomputable section
open Finset
namespace Sec7.Peel

variable {A : Type*}

/-- Ambient expansion of every subset of a piece up to half its size. -/
def Expands (B : Finset A → ℝ) (h : ℝ) (J : Finset A) : Prop :=
  ∀ Y ⊆ J, 2 * Y.card ≤ J.card → h * (Y.card : ℝ) ≤ B Y

variable [DecidableEq A]

/-- The input supplied by the local spectral estimate and a level cut.
The improved U need not be contained in X. -/
def Improves (B : Finset A → ℝ) (h α : ℝ) (X : Finset A) : Prop :=
  ∀ T ⊆ X, T.Nonempty → B T < h * (T.card : ℝ) →
    ∃ U : Finset A, 4 * ((U \ T).card + (T \ U).card) ≤ T.card ∧
      B U ≤ α * (T.card : ℝ)

/-- The blocks are disjoint and nonempty and their union equals the starting region. -/
def Partitions (X : Finset A) (P : Finset (Finset A)) : Prop :=
  P.biUnion id = X ∧ (P : Set (Finset A)).PairwiseDisjoint id ∧
    ∀ J ∈ P, J.Nonempty

private theorem prepend {R U : Finset A} {P : Finset (Finset A)}
    (hne : (R ∩ U).Nonempty) (hp : Partitions (R \ U) P) :
    R ∩ U ∉ P ∧ Partitions R (insert (R ∩ U) P) := by
  have sub : ∀ J ∈ P, J ⊆ R \ U := by
    intro J hJ
    rw [← hp.1]
    exact subset_biUnion_of_mem id hJ
  have sep : ∀ J ∈ P, Disjoint (R ∩ U) J :=
    fun J hJ => (disjoint_sdiff_inter R U).symm.mono_right (sub J hJ)
  have fresh : R ∩ U ∉ P := by
    intro hmem
    obtain ⟨x, hx⟩ := hne
    exact disjoint_left.mp (sep _ hmem) hx hx
  refine ⟨fresh, ?_, ?_, ?_⟩
  · rw [biUnion_insert, hp.1, id_eq, union_comm, sdiff_union_inter]
  · rw [coe_insert]
    exact hp.2.1.insert (fun J hJ _ => sep J hJ)
  · rw [forall_mem_insert]
    exact ⟨hne, hp.2.2⟩

/-- A cardinality minimum among all deficient subsets forces expansion of every
small subset of the new piece, even though U may change a quarter of T. -/
theorem onePeel (B : Finset A → ℝ) (h α : ℝ) (R : Finset A)
    (hB : ∀ T, 0 ≤ B T) (hα : 0 ≤ α) (improve : Improves B h α R)
    (bad : ∃ T ⊆ R, B T < h * (T.card : ℝ)) :
    ∃ U : Finset A, (R ∩ U).Nonempty ∧ Expands B h (R ∩ U) ∧
      B U ≤ (4 / 3) * α * ((R ∩ U).card : ℝ) := by
  let poor := R.powerset.filter fun T => B T < h * (T.card : ℝ)
  have mem : ∀ T, T ∈ poor ↔ T ⊆ R ∧ B T < h * (T.card : ℝ) :=
    fun _ => by simp only [poor, mem_filter, mem_powerset]
  have nonempty : poor.Nonempty := by
    obtain ⟨T, ht, hb⟩ := bad
    exact ⟨T, (mem T).mpr ⟨ht, hb⟩⟩
  obtain ⟨T, ht, hmin⟩ := poor.exists_min_image Finset.card nonempty
  obtain ⟨hsub, hbad⟩ := (mem T).mp ht
  have htne : T.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero] at hbad
    exact (hB ∅).not_gt hbad
  obtain ⟨U, hclose, hcut⟩ := improve T hsub htne hbad
  have hinside : (T ∩ U).card ≤ (R ∩ U).card :=
    card_le_card (inter_subset_inter hsub (Subset.refl U))
  have hupper : (R ∩ U).card ≤ U.card := card_le_card inter_subset_right
  have h1 := card_sdiff_add_card_inter T U
  have h2 := card_le_card_sdiff_add_card (s := U) (t := T)
  have hlow : 3 * T.card ≤ 4 * (R ∩ U).card := by omega
  have hhigh : (R ∩ U).card < 2 * T.card := by
    have hpos := card_pos.mpr htne
    omega
  refine ⟨U, ?_, ?_, ?_⟩
  · have hpos := card_pos.mpr htne
    exact card_pos.mp (by omega)
  · intro Y hY hsmall
    by_contra! hb
    have hy := hmin Y ((mem Y).mpr ⟨hY.trans inter_subset_left, hb⟩)
    omega
  · have hl : (3 : ℝ) * T.card ≤ 4 * (R ∩ U).card := by exact_mod_cast hlow
    have hmul := mul_le_mul_of_nonneg_left hl hα
    linarith only [hmul, hcut]

/-- Abstract partition theorem. The split inequality charges the extra boundary
of the two children to the improved cut, with B and cost both ambient. -/
theorem peel (B cost : Finset A → ℝ) (h α : ℝ) (X : Finset A)
    (hB : ∀ T, 0 ≤ B T) (hc : ∀ T, 0 ≤ cost T) (hα : 0 ≤ α)
    (split : ∀ R U, cost (R ∩ U) + cost (R \ U) ≤ cost R + B U)
    (improve : Improves B h α X) :
    ∃ P : Finset (Finset A), Partitions X P ∧ (∀ J ∈ P, Expands B h J) ∧
      ∑ J ∈ P, cost J ≤ cost X + (4 / 3) * α * (X.card : ℝ) := by
  revert improve
  induction X using Finset.strongInductionOn with
  | _ R ih =>
    intro improve
    by_cases bad : ∃ T ⊆ R, B T < h * (T.card : ℝ)
    · obtain ⟨U, hne, hexp, hpay⟩ := onePeel B h α R hB hα improve bad
      have hlt : R \ U ⊂ R := by
        obtain ⟨x, hx⟩ := hne
        exact (ssubset_iff_of_subset sdiff_subset).mpr
          ⟨x, (mem_inter.mp hx).1, fun h => (mem_sdiff.mp h).2 (mem_inter.mp hx).2⟩
      have himp : Improves B h α (R \ U) :=
        fun T hT => improve T (hT.trans sdiff_subset)
      obtain ⟨P, hp, hpieces, hcost⟩ := ih (R \ U) hlt himp
      obtain ⟨fresh, hpart⟩ := prepend hne hp
      refine ⟨insert (R ∩ U) P, hpart, ?_, ?_⟩
      · rw [forall_mem_insert]
        exact ⟨hexp, hpieces⟩
      have hsize : ((R ∩ U).card : ℝ) + ((R \ U).card : ℝ) = R.card := by
        exact_mod_cast card_inter_add_card_sdiff R U
      rw [sum_insert fresh, ← hsize, mul_add]
      linarith only [hpay, split R U, hcost]
    · by_cases hne : R.Nonempty
      · refine ⟨{R}, ?_, ?_, ?_⟩
        · simp [Partitions, hne]
        · intro J hJ
          obtain rfl := mem_singleton.mp hJ
          intro Y hY _
          exact le_of_not_gt fun hb => bad ⟨Y, hY, hb⟩
        · rw [sum_singleton]
          exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hα)
            (Nat.cast_nonneg _))
      · rw [not_nonempty_iff_eq_empty.mp hne]
        exact ⟨∅, by simp [Partitions], by simp, by simpa using hc ∅⟩

section Directed
variable [Fintype A]

/-- Total weight of directed arcs leaving J. -/
def outgoing (w : A → A → ℝ) (J : Finset A) : ℝ :=
  ∑ x, ∑ y, if x ∈ J ∧ y ∉ J then w x y else 0

/-- Cut counting all directed arcs between U and its complement, in both directions. -/
def cut (w : A → A → ℝ) (U : Finset A) : ℝ :=
  ∑ x, ∑ y, if (x ∈ U ∧ y ∉ U) ∨ (x ∉ U ∧ y ∈ U) then w x y else 0

/-- Each newly separated directed arc pays once. Arcs leaving the old region
were already counted in its outgoing boundary. -/
theorem chargeSplit (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y) (R U : Finset A) :
    outgoing w (R ∩ U) + outgoing w (R \ U) ≤ outgoing w R + cut w U := by
  simp only [outgoing, cut, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases xr : x ∈ R <;> by_cases yr : y ∈ R <;>
    by_cases xu : x ∈ U <;> by_cases yu : y ∈ U <;> simp [xr, yr, xu, yu, hw]

/-- Directed form for a bin, allowing loops, parallel arcs, and either orientation.
For permutation graphs w counts generator arcs and cut is the sum of symmetric
differences. The total outgoing cost includes arcs from X to excluded points. -/
theorem directedPeel (w : A → A → ℝ) (hw : ∀ x y, 0 ≤ w x y) (h α : ℝ)
    (X : Finset A) (hα : 0 ≤ α) (improve : Improves (cut w) h α X) :
    ∃ P : Finset (Finset A), Partitions X P ∧ (∀ J ∈ P, Expands (cut w) h J) ∧
      ∑ J ∈ P, outgoing w J ≤ outgoing w X + (4 / 3) * α * (X.card : ℝ) := by
  refine peel (cut w) (outgoing w) h α X ?_ ?_ hα (chargeSplit w hw) improve
  · intro T
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split <;> simp [hw]
  · intro T
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split <;> simp [hw]

end Directed


end Sec7.Peel
