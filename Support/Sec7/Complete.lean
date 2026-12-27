import Support.Sec7.BinTransport
import Support.Sec7.Peel
import Mathlib.Data.Finset.SymmDiff

/-!
# Completion inside pieces of a permutation graph

The supplied partition may cover only R. Every vertex outside R is given a
singleton piece. Changes are counted exactly on each supplied piece, while
the total contribution of the excluded vertices is bounded by degree times size.
-/

noncomputable section
open Finset
open scoped symmDiff
namespace Sec7.Complete
open Peel BinTransport

variable {A S : Type*} [Fintype A] [DecidableEq A]

/-- A completed permutation preserves the piece in both directions and agrees
with the old permutation on every arc internal to it. -/
structure Keeps (σ τ : Equiv.Perm A) (J : Finset A) : Prop where
  preserve : ∀ x, τ x ∈ J ↔ x ∈ J
  internal : ∀ x ∈ J, σ x ∈ J → τ x = σ x

omit [Fintype A] [DecidableEq A] in
theorem Keeps.inverse {σ τ : Equiv.Perm A} {J : Finset A} (h : Keeps σ τ J) :
    Keeps σ.symm τ.symm J := by
  constructor
  · intro x
    simpa using (h.preserve (τ.symm x)).symm
  · intro x hx hy
    apply τ.injective
    rw [τ.apply_symm_apply, h.internal _ hy (by simpa using hx), σ.apply_symm_apply]

private def cell (P : Finset (Finset A)) (x : A) : Finset A :=
  univ.filter fun y => y = x ∨ ∃ J ∈ P, x ∈ J ∧ y ∈ J

private theorem self_cell (P : Finset (Finset A)) (x : A) : x ∈ cell P x :=
  mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩

private theorem cell_eq {R : Finset A} {P : Finset (Finset A)} (hp : Partitions R P)
    {J : Finset A} (hJ : J ∈ P) {x : A} (hx : x ∈ J) : cell P x = J := by
  ext y
  simp only [cell, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl|⟨K,hK,hxK,hy⟩)
    · exact hx
    · by_cases e : J = K
      · exact e.symm ▸ hy
      exact (disjoint_left.mp (hp.2.1 hJ hK e) hx hxK).elim
  · exact fun hy => Or.inr ⟨J, hJ, hx, hy⟩

private def code (J : Finset A) : ℤ := ((Fintype.equivFin (Finset A) J).val : ℤ)

omit [DecidableEq A] in
private theorem code_inj : Function.Injective (code : Finset A → ℤ) := by
  intro J K h
  apply (Fintype.equivFin (Finset A)).injective
  apply Fin.ext
  unfold code at h
  exact_mod_cast h

/-- Complete the partial bijection on all pieces simultaneously, including
every excluded point as a singleton. -/
theorem one (σ : Equiv.Perm A) {R : Finset A} {P : Finset (Finset A)}
    (hp : Partitions R P) :
    ∃ τ : Equiv.Perm A, (∀ J ∈ P, Keeps σ τ J) ∧ (∀ x ∉ R, τ x = x) := by
  obtain ⟨τ, hτ, same⟩ := Bins.complete σ σ.symm (fun x => code (cell P x))
  have he (x : A) : cell P (τ x) = cell P x := code_inj (hτ x)
  refine ⟨τ, ?_, ?_⟩
  · intro J hJ
    constructor
    · intro x
      constructor
      · intro h
        rw [← cell_eq hp hJ h, he]
        exact self_cell _ _
      · intro h
        rw [← cell_eq hp hJ h, ← he]
        exact self_cell _ _
    · intro x hx hσ
      exact same x (σ.symm_apply_apply x) (congrArg code
        ((cell_eq hp hJ hσ).trans (cell_eq hp hJ hx).symm))
  · intro x hx
    have h : τ x ∈ cell P x := (he x) ▸ self_cell P (τ x)
    rcases (mem_filter.mp h).2 with eq|⟨K,hK,hxK,_⟩
    · exact eq
    · apply (hx _).elim
      rw [← hp.1]
      exact mem_biUnion.mpr ⟨K, hK, hxK⟩

/-- Symmetric-difference count in the original notation of Section 7. -/
def displacement (σ : Equiv.Perm A) (Y : Finset A) : ℝ :=
  ((Y.image σ ∆ Y).card : ℝ)

private theorem realCard (Y : Finset A) :
    (Y.card : ℝ) = ∑ x, if x ∈ Y then (1:ℝ) else 0 := by
  have he : univ.filter (fun x => x ∈ Y) = Y := by ext; simp
  rw [← sum_filter, he]
  simp

theorem displacement_arcs (σ : Equiv.Perm A) (Y : Finset A) :
    displacement σ Y =
    ∑ x, if (x ∈ Y ∧ σ x ∉ Y) ∨ (x ∉ Y ∧ σ x ∈ Y) then (1:ℝ) else 0 := by
  unfold displacement
  rw [realCard, ← σ.bijective.sum_comp]
  apply sum_congr rfl
  intro x _
  have mem : σ x ∈ Y.image σ ↔ x ∈ Y := by simp [mem_image]
  simp only [mem_symmDiff, mem]
  by_cases hx : x ∈ Y <;> by_cases hy : σ x ∈ Y <;> simp [hx, hy]

theorem displacement_symm (σ : Equiv.Perm A) (Y : Finset A) :
    displacement σ.symm Y = displacement σ Y := by
  rw [displacement_arcs, displacement_arcs, ← σ.bijective.sum_comp]
  apply sum_congr rfl
  intro x _
  rw [σ.symm_apply_apply]
  by_cases hx : x ∈ Y <;> by_cases hy : σ x ∈ Y <;> simp [hx, hy]

theorem displacement_compl {σ τ : Equiv.Perm A} {J Y : Finset A}
    (h : Keeps σ τ J) (hy : Y ⊆ J) :
    displacement τ (J \ Y) = displacement τ Y := by
  rw [displacement_arcs, displacement_arcs]
  apply sum_congr rfl
  intro x _
  simp only [mem_sdiff, h.preserve]
  by_cases hx : x ∈ J
  · by_cases a : x ∈ Y <;> by_cases b : τ x ∈ Y <;> simp [hx, a, b]
  · have a : x ∉ Y := fun k => hx (hy k)
    have b : τ x ∉ Y := fun k => hx ((h.preserve x).mp (hy k))
    simp [hx, a, b]

theorem displacement_out (σ : Equiv.Perm A) (Y : Finset A) :
    displacement σ Y = 2 * ∑ x, if x ∈ Y ∧ σ x ∉ Y then (1:ℝ) else 0 := by
  let v (x : A) := if x ∈ Y then (1:ℝ) else 0
  apply add_right_cancel (b := ∑ x, v x)
  conv_rhs => rhs; rw [← σ.bijective.sum_comp v]
  rw [displacement_arcs, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ Y <;> by_cases hy : σ x ∈ Y <;> norm_num [hx, hy, v]

variable [Fintype S]

/-- Count each generator arc once, even for loops and repeated generators. -/
def arcs (σ : S → Equiv.Perm A) (x y : A) : ℝ :=
  ∑ s, if σ s x = y then 1 else 0

omit [Fintype A] in
theorem arcs_nn (σ : S → Equiv.Perm A) (x y : A) : 0 ≤ arcs σ x y :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem rows (σ : S → Equiv.Perm A) (x : A) :
    ∑ y, arcs σ x y = (Fintype.card S : ℝ) := by
  unfold arcs
  rw [sum_comm]
  simp

theorem cols (σ : S → Equiv.Perm A) (y : A) :
    ∑ x, arcs σ x y = (Fintype.card S : ℝ) := by
  unfold arcs
  rw [sum_comm]
  simp [Equiv.apply_eq_iff_eq_symm_apply]

private theorem count (σ : S → Equiv.Perm A) (p : A → A → Prop) [DecidableRel p] :
    (∑ x, ∑ y, if p x y then arcs σ x y else 0) =
    ∑ x, ∑ s, if p x (σ s x) then (1:ℝ) else 0 := by
  have eq (x y : A) : (if p x y then arcs σ x y else 0) =
      ∑ s, if σ s x = y then (if p x y then (1:ℝ) else 0) else 0 := by
    by_cases h : p x y <;> simp [h, arcs]
  simp only [eq]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp

theorem cut_displacement (σ : S → Equiv.Perm A) (Y : Finset A) :
    cut (arcs σ) Y = ∑ s, displacement (σ s) Y := by
  unfold cut
  rw [count σ (fun x y => (x ∈ Y ∧ y ∉ Y) ∨ (x ∉ Y ∧ y ∈ Y)), sum_comm]
  simp only [displacement_arcs]

theorem cut_out (σ : S → Equiv.Perm A) (Y : Finset A) :
    cut (arcs σ) Y = 2 * outgoing (arcs σ) Y := by
  rw [cut_displacement]
  unfold outgoing
  rw [count σ (fun x y => x ∈ Y ∧ y ∉ Y)]
  conv_rhs => rhs; rw [sum_comm]
  simp only [displacement_out, mul_sum]

theorem double (σ : S → Equiv.Perm A) (Y : Finset A) :
    cut (arcs (permutations σ)) Y = 2 * ∑ s, displacement (σ s) Y := by
  rw [cut_displacement, Fintype.sum_sum_type]
  simp only [permutations, Sum.elim_inl, Sum.elim_inr, displacement_symm, two_mul]


/-- Count changes at the sources in J, with multiplicity in the generator list. -/
def edits (σ τ : S → Equiv.Perm A) (J : Finset A) : ℝ :=
  ∑ x ∈ J, ∑ s, if τ s x = σ s x then 0 else 1

theorem exact_edits (σ τ : S → Equiv.Perm A) (J : Finset A)
    (h : ∀ s, Keeps (σ s) (τ s) J) :
    edits σ τ J = outgoing (arcs σ) J := by
  have he : univ.filter (fun x => x ∈ J) = J := by ext; simp
  unfold outgoing edits
  rw [count σ (fun x y => x ∈ J ∧ y ∉ J)]
  conv_lhs => arg 1; rw [← he]
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ J
  · rw [if_pos hx]
    refine sum_congr rfl fun s _ => ?_
    by_cases hy : σ s x ∈ J
    · simp [hx, hy, (h s).internal x hx hy]
    · have hn : τ s x ≠ σ s x := by
        intro e
        exact hy (e ▸ ((h s).preserve x).mpr hx)
      simp [hx, hy, hn]
  · simp [hx]

/-- Exact total charge over the covered region and an upper bound including all
excluded points. These are counting masses in a bin of constant vertex weight. -/
theorem edit_budget (σ τ : S → Equiv.Perm A) {R : Finset A} {P : Finset (Finset A)}
    (hp : Partitions R P) (h : ∀ J ∈ P, ∀ s, Keeps (σ s) (τ s) J) :
    edits σ τ R = (∑ J ∈ P, outgoing (arcs σ) J) ∧
    edits σ τ univ ≤ (∑ J ∈ P, outgoing (arcs σ) J) +
      (univ \ R).card * (Fintype.card S : ℝ) := by
  have charge : edits σ τ R = ∑ J ∈ P, outgoing (arcs σ) J := by
    unfold edits
    rw [← hp.1, sum_biUnion hp.2.1]
    exact sum_congr rfl fun J hJ => exact_edits σ τ J (h J hJ)
  refine ⟨charge, ?_⟩
  have ex : edits σ τ (univ \ R) ≤ (univ \ R).card * (Fintype.card S : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ univ \ R, ∑ _s : S, (1:ℝ) := by
        refine sum_le_sum fun x _ => sum_le_sum fun s _ => ?_
        split <;> norm_num
      _ = _ := by simp
  have eq : edits σ τ (univ \ R) + edits σ τ R = edits σ τ univ :=
    sum_sdiff (subset_univ R)
  linarith only [eq, ex, charge]

/-- Only the arcs exiting J can contribute to a decrease in the smaller cut. -/
theorem cut_loss (σ τ : S → Equiv.Perm A) {J Y : Finset A}
    (h : ∀ s, Keeps (σ s) (τ s) J) (hy : Y ⊆ J) :
    cut (arcs σ) Y ≤ cut (arcs τ) Y + 2 * outgoing (arcs σ) J := by
  rw [cut_out, cut_out, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold outgoing
  rw [count σ (fun x y => x ∈ Y ∧ y ∉ Y), count τ (fun x y => x ∈ Y ∧ y ∉ Y),
      count σ (fun x y => x ∈ J ∧ y ∉ J)]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun s _ => ?_
  by_cases hx : x ∈ Y
  · have hj := hy hx
    by_cases hk : σ s x ∈ J
    · simp [hx, hj, hk, (h s).internal x hj hk]
    · by_cases a : σ s x ∈ Y <;> by_cases b : τ s x ∈ Y <;> norm_num [hx, hj, hk, a, b]
  · simp only [hx, false_and, if_false, zero_add]
    split <;> norm_num

/-- A common lower bound valid on either side of a cut inside J. -/
theorem smaller_side (σ τ : S → Equiv.Perm A) {J : Finset A}
    (h : ∀ s, Keeps (σ s) (τ s) J) (b : ℝ) (hx : Expands (cut (arcs σ)) b J)
    (Y : Finset A) (hy : Y ⊆ J) :
    b * (min Y.card (J \ Y).card : ℕ) ≤
      cut (arcs τ) Y + 2 * outgoing (arcs σ) J := by
  have hsize := card_sdiff_add_card_eq_card hy
  rcases le_total Y.card (J \ Y).card with hle|hle
  · rw [min_eq_left hle]
    exact (hx Y hy (by omega)).trans (cut_loss σ τ h hy)
  · rw [min_eq_right hle]
    have hc : cut (arcs τ) (J \ Y) = cut (arcs τ) Y := by
      rw [cut_displacement, cut_displacement]
      exact sum_congr rfl fun s _ => displacement_compl (h s) hy
    have hl := (hx (J \ Y) sdiff_subset (by omega)).trans (cut_loss σ τ h sdiff_subset)
    rwa [hc] at hl

omit [Fintype A] [DecidableEq A] [Fintype S] in
theorem formal (σ τ : S → Equiv.Perm A) {J : Finset A}
    (h : ∀ s, Keeps (σ s) (τ s) J) :
    ∀ s, Keeps (permutations σ s) (permutations τ s) J := by
  intro s
  cases s with
  | inl a => exact h a
  | inr a => exact (h a).inverse

/-- The displayed expansion estimate of Section 7 in counting probabilities. -/
theorem expansion (σ τ : S → Equiv.Perm A) {J : Finset A} (hj : J.Nonempty)
    (h : ∀ s, Keeps (σ s) (τ s) J) (b ξ : ℝ)
    (hx : Expands (cut (arcs (permutations σ))) b J)
    (hsmall : outgoing (arcs (permutations σ)) J ≤ ξ * J.card)
    (Y : Finset A) (hy : Y ⊆ J) :
    (b / 2) * (min Y.card (J \ Y).card : ℕ) / J.card - ξ ≤
      (∑ s, displacement (τ s) Y) / J.card := by
  have hl := smaller_side (permutations σ) (permutations τ) (formal σ τ h) b hx Y hy
  rw [double] at hl
  have hpos : (0 : ℝ) < J.card := Nat.cast_pos.mpr (card_pos.mpr hj)
  rw [sub_le_iff_le_add, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  linarith only [hl, hsmall]

theorem excluded (σ : S → Equiv.Perm A) (R : Finset A) :
    outgoing (arcs σ) R ≤ (univ \ R).card * (Fintype.card S : ℝ) := by
  unfold outgoing
  rw [sum_comm]
  calc
    _ ≤ ∑ y, if y ∉ R then (Fintype.card S : ℝ) else 0 := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ R
      · simp [hy]
      · rw [if_pos hy, ← cols σ y]
        refine sum_le_sum fun x _ => ?_
        split
        · exact le_rfl
        · exact arcs_nn σ x y
    _ = _ := by
      have hf : univ.filter (fun y => y ∉ R) = univ \ R := by ext; simp
      rw [← sum_filter, hf, sum_const, nsmul_eq_mul]

/-- Apply this once per original bin. P may partition a strict subset R of the
bin, as in the output of local smoothing and peeling. The bound B is the total
additional crossing cost of the peels. All counted edits use formal inverses. -/
theorem complete (σ : S → Equiv.Perm A) {R : Finset A} {P : Finset (Finset A)}
    (hp : Partitions R P) (b B : ℝ)
    (hx : ∀ J ∈ P, Expands (cut (arcs (permutations σ))) b J)
    (hB : (∑ J ∈ P, outgoing (arcs (permutations σ)) J) ≤
      outgoing (arcs (permutations σ)) R + B) :
    ∃ τ : S → Equiv.Perm A,
      (∀ s x, x ∉ R → τ s x = x) ∧
      (∀ J ∈ P, ∀ s, Keeps (permutations σ s) (permutations τ s) J) ∧
      (∀ J ∈ P, edits (permutations σ) (permutations τ) J =
        outgoing (arcs (permutations σ)) J) ∧
      edits (permutations σ) (permutations τ) univ ≤
        2 * (univ \ R).card * (Fintype.card (S ⊕ S) : ℝ) + B ∧
      (∀ J ∈ P, ∀ ξ : ℝ, outgoing (arcs (permutations σ)) J ≤ ξ * J.card →
        ∀ Y ⊆ J, (b / 2) * (min Y.card (J \ Y).card : ℕ) / J.card - ξ ≤
          (∑ s, displacement (τ s) Y) / J.card) := by
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice fun s => one (σ s) hp
  have keep (J : Finset A) (hJ : J ∈ P) (s : S) := (hτ s).1 J hJ
  have signed (J : Finset A) (hJ : J ∈ P) := formal σ τ (keep J hJ)
  have budget := (edit_budget (permutations σ) (permutations τ) hp signed).2
  refine ⟨τ, fun s => (hτ s).2, signed,
      fun J hJ => exact_edits _ _ J (signed J hJ), ?_, ?_⟩
  · linarith only [budget, hB, excluded (permutations σ) R]
  · exact fun J hJ ξ => expansion σ τ (hp.2.2 J hJ) (keep J hJ) b ξ (hx J hJ)


end Sec7.Complete
