import Support.Sec7.Complete
import Support.Sec7.Transport

/-!
# Weighted completion on all the bins of a coordinate

The vertices of different bins can have different types and sizes. A per-bin
estimate linear in relator failures and bin size suffices. Only the weighted
sum of the failures has to be small. Markov's bound excludes high-crossing
pieces in original trace mass, leaving the same expansion estimate everywhere.
-/
noncomputable section
open Finset
namespace Sec7.Across
open Peel Complete BinTransport

section Single
variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S]

def changeMass (w : A → ℝ) (σ τ : S → Equiv.Perm A) : ℝ :=
  ∑ x, ∑ s, if τ s x = σ s x then 0 else w x

theorem change_le (w : A → ℝ) (σ τ : S → Equiv.Perm A)
    (m : ℝ) (hm : ∀ x, w x ≤ m) :
    changeMass w σ τ ≤ m * edits σ τ univ := by
  simp only [changeMass, edits, mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun s _ => ?_
  by_cases h : τ s x = σ s x <;> simp [h, hm]

theorem high_crossings (σ : S → Equiv.Perm A) (P : Finset (Finset A))
    (w : A → ℝ) (m ξ : ℝ) (hm : 0 ≤ m) (hξ : 0 < ξ) (hw : ∀ x, w x ≤ m) :
    let high := P.filter fun J => ξ * J.card < outgoing (arcs σ) J
    ξ * (∑ J ∈ high, ∑ x ∈ J, w x) ≤ m * ∑ J ∈ P, outgoing (arcs σ) J := by
  intro high
  calc
    _ ≤ ∑ J ∈ high, m * outgoing (arcs σ) J := by
      rw [mul_sum]
      refine sum_le_sum fun J hJ => ?_
      have h := mul_le_mul_of_nonneg_left (mem_filter.mp hJ).2.le hm
      have hc : (∑ x ∈ J, w x) ≤ J.card * m := by
        simpa only [sum_const, nsmul_eq_mul] using
          (sum_le_sum (s := J) fun x _ => hw x)
      linarith only [h, mul_le_mul_of_nonneg_left hc hξ.le]
    _ ≤ ∑ J ∈ P, m * outgoing (arcs σ) J := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro J _ _
      refine mul_nonneg hm (sum_nonneg fun x _ => sum_nonneg fun y _ => ?_)
      split
      · exact arcs_nn σ x y
      · exact le_rfl
    _ = _ := (mul_sum _ _ _).symm

end Single

section Many
variable {I S : Type*} {A : I → Type*} [Fintype I] [Fintype S]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The per-bin hypothesis has exactly the form of the output of full_partition,
after taking the formal generator list and collecting its two coefficients. -/
theorem weighted
    (σ : ∀ i, S → Equiv.Perm (A i)) (w : ∀ i, A i → ℝ)
    (m error : I → ℝ) (ρ h C D e ξ : ℝ)
    (hm : ∀ i, 0 ≤ m i) (htotal : (∑ i, m i * (Fintype.card (A i) : ℝ)) = 1)
    (hρ : 0 ≤ ρ) (hw : ∀ i x, w i x ≤ ρ * m i) (hξ : 0 < ξ)
    (hC : 0 ≤ C) (he : (∑ i, m i * error i) ≤ e)
    (localBound : ∀ i, ∃ P : Finset (Finset (A i)), Partitions univ P ∧
      (∀ J ∈ P, Expands (cut (arcs (permutations (σ i)))) h J) ∧
      (∑ J ∈ P, outgoing (arcs (permutations (σ i))) J) ≤
        C * error i + D * (Fintype.card (A i) : ℝ)) :
    ∃ (P bad : ∀ i, Finset (Finset (A i))) (τ : ∀ i, S → Equiv.Perm (A i)),
      (∀ i, Partitions univ (P i)) ∧ (∀ i, bad i ⊆ P i) ∧
      (∀ i, ∀ J ∈ P i, ∀ s, Keeps (permutations (σ i) s) (permutations (τ i) s) J) ∧
      (∑ i, m i * edits (permutations (σ i)) (permutations (τ i)) univ) ≤ C * e + D ∧
      (∑ i, changeMass (w i) (permutations (σ i)) (permutations (τ i))) ≤
        ρ * (C * e + D) ∧
      (∑ i, ∑ J ∈ bad i, ∑ x ∈ J, w i x) ≤ ρ * (C * e + D) / ξ ∧
      (∀ i, ∀ J ∈ P i, J ∉ bad i →
        outgoing (arcs (permutations (σ i))) J ≤ ξ * J.card ∧
        ∀ Y ⊆ J, (h / 2) * (min Y.card (J \ Y).card : ℕ) / J.card - ξ ≤
          (∑ s, displacement (τ i s) Y) / J.card) := by
  obtain ⟨P, hp⟩ := Classical.axiomOfChoice localBound
  let W (i : I) := arcs (permutations (σ i))
  let bad (i : I) := (P i).filter fun J => ξ * J.card < outgoing (W i) J
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice fun i =>
    Classical.axiomOfChoice fun s => one (σ i s) (hp i).1
  have keep (i : I) (J : Finset (A i)) (hJ : J ∈ P i) (s : S) :=
    (hτ i s).1 J hJ
  have signed (i : I) (J : Finset (A i)) (hJ : J ∈ P i) :=
    formal (σ i) (τ i) (keep i J hJ)
  let c (i : I) := ∑ J ∈ P i, outgoing (W i) J
  have eq (i : I) : edits (permutations (σ i)) (permutations (τ i)) univ = c i :=
    (edit_budget _ _ (hp i).1 (signed i)).1
  have total : (∑ i, m i * c i) ≤ C * e + D := by
    calc
      _ ≤ ∑ i, (C * (m i * error i) + D * (m i * (Fintype.card (A i) : ℝ))) := by
        refine sum_le_sum fun i _ => ?_
        have hi : c i ≤ C * error i + D * (Fintype.card (A i) : ℝ) := (hp i).2.2
        linarith only [mul_le_mul_of_nonneg_left hi (hm i)]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, htotal, mul_one]
        exact add_le_add (mul_le_mul_of_nonneg_left he hC) le_rfl
  have traceCost : (∑ i, ρ * m i * c i) ≤ ρ * (C * e + D) := by
    simp only [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left total hρ
  refine ⟨P, bad, τ, fun i => (hp i).1, fun _ => filter_subset _ _, signed,
    ?_, ?_, ?_, ?_⟩
  · simpa only [eq] using total
  · refine le_trans (sum_le_sum fun i _ => ?_) traceCost
    rw [← eq]
    exact change_le _ _ _ _ (hw i)
  · rw [le_div_iff₀ hξ, mul_comm, mul_sum]
    refine le_trans (sum_le_sum fun i _ => ?_) traceCost
    exact high_crossings _ _ _ _ ξ (mul_nonneg hρ (hm i)) hξ (hw i)
  · intro i J hJ good
    have hsmall : outgoing (W i) J ≤ ξ * J.card :=
      le_of_not_gt fun ht => good (mem_filter.mpr ⟨hJ, ht⟩)
    exact ⟨hsmall, expansion _ _ ((hp i).1.2.2 J hJ) (keep i J hJ) h ξ
      ((hp i).2.1 J hJ) hsmall⟩

end Many
end Sec7.Across

namespace Sec7.Across
open BinTransport

section Sum
variable {I S α : Type*} {A : I → Type*}

/-- Paste permutations on disjoint bins and return to the original atom type
through an arbitrary identification with the disjoint union. -/
def glue (e : α ≃ Σ i, A i) (σ : ∀ i, S → Equiv.Perm (A i)) (s : S) : Equiv.Perm α :=
  (e.trans (Equiv.sigmaCongrRight fun i => σ i s)).trans e.symm

theorem glue_apply (e : α ≃ Σ i, A i) (σ : ∀ i, S → Equiv.Perm (A i)) (s : S)
    (i : I) (x : A i) :
    glue e σ s (e.symm ⟨i,x⟩) = e.symm ⟨i,σ i s x⟩ := by
  simp only [glue, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

variable [Fintype α] [Fintype I] [Fintype S] [DecidableEq α]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

theorem glue_mass (e : α ≃ Σ i, A i) (w : α → ℝ)
    (σ τ : ∀ i, S → Equiv.Perm (A i)) :
    changeMass w (glue e σ) (glue e τ) =
      ∑ i, changeMass (fun x => w (e.symm ⟨i,x⟩)) (σ i) (τ i) := by
  unfold changeMass
  rw [← e.symm.bijective.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
  simp [glue_apply]

end Sum

section Matrix
variable {A S α L : Type*} [Ring A] [StarRing A] [Fintype α]
    [DecidableEq α] [Fintype S]

theorem edit_loss (p : S → α → α → ℝ) (w : α → ℝ) (hp : ∀ s x y, 0 ≤ p s x y)
    (hrow : ∀ s x, ∑ y, p s x y = w x) (σ τ : S → Equiv.Perm α) :
    Bins.missed p τ ≤ Bins.missed p σ + changeMass w σ τ := by
  unfold Bins.missed changeMass
  rw [sum_comm (f := fun x s => if τ s x = σ s x then 0 else w x)]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun x _ => ?_
  by_cases h : τ s x = σ s x
  · simp [h]
  rw [if_neg h]
  have old : 0 ≤ ∑ y, if σ s x = y then 0 else p s x y := by
    refine sum_nonneg fun y _ => ?_
    split <;> simp [hp]
  refine le_trans ?_ (le_add_of_nonneg_left old)
  rw [← hrow s x]
  refine sum_le_sum fun y _ => ?_
  split <;> simp [hp]

theorem positive_changes (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (σ τ : S → Equiv.Perm α) :
    changeMass w σ τ ≤ changeMass w (permutations σ) (permutations τ) := by
  unfold changeMass
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_sum_type]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun s _ => ?_
  split <;> simp [hw]

/-- Restore the exact hypothesis of the simultaneous test argument after
weighted edits. The original overlaps, not conjugated mean weights, pay for
each changed row. Formal inverse bounds follow by taking adjoints. -/
theorem completed (E : Resolution α A) (t : Tr A) (piece : α → L)
    (u : S → A) (hu : ∀ s, Un (u s)) (σ τ : S → Equiv.Perm α)
    (d r shift D : ℝ) (realized : Realization E t u d r shift σ)
    (inside : ∀ s x, piece (τ s x) = piece x)
    (hedits : changeMass (E.mass t) (permutations σ) (permutations τ) ≤ D) :
    TestBridge.Completed E t piece (letters u) (permutations τ) (4 * (r + D)) := by
  have hp : ∀ s x y, 0 ≤ E.overlap E t (u s) x y := fun _ _ _ => t.nn _
  have hw : ∀ x, 0 ≤ E.mass t x := by
    intro x
    have hx := t.nn (E.p x)
    rwa [Tr.Q, (E.proj x).symm, (E.proj x).sq] at hx
  have hm := (edit_loss (fun s => E.overlap E t (u s)) (E.mass t) hp
    (fun s => E.rows E t (u s) (hu s)) σ τ).trans
    (add_le_add realized.missed ((positive_changes _ hw σ τ).trans hedits))
  have implemented := realizeAll E t u τ (r+D) hm
  refine ⟨lettersUn u hu, ?_, ?_⟩
  · intro g x
    cases g with
    | inl a => exact inside a x
    | inr a => simpa using (inside a ((τ a).symm x)).symm
  · intro g b
    cases g with
    | inl a => exact implemented a b
    | inr a => exact BinTransport.inverse E t _ _ _ (implemented a) b

end Matrix

end Sec7.Across

namespace Sec7.Across
open Peel Complete
variable {I S α : Type*} {A : I → Type*} [Fintype α] [DecidableEq α]
  [DecidableEq I] [Fintype I] [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)]

def block {B : Type*} [DecidableEq B] (P : Finset (Finset B)) (x : B) : Finset B :=
  (P.filter fun J => x ∈ J).biUnion id

def label (e : α ≃ Σ i, A i) (P : ∀ i, Finset (Finset (A i))) (x : α) :
    Σ i, Finset (A i) :=
  ⟨(e x).1, block (P (e x).1) (e x).2⟩

omit [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem label_apply (e : α ≃ Σ i, A i) (P : ∀ i, Finset (Finset (A i))) (i : I)
    (x : A i) : label e P (e.symm ⟨i,x⟩) = ⟨i, block (P i) x⟩ :=
  congrArg (fun z : Σ i, A i => (⟨z.1, block (P z.1) z.2⟩ : Σ i, Finset (A i)))
    (e.apply_symm_apply ⟨i,x⟩)

private theorem block_eq {B : Type*} [Fintype B] [DecidableEq B] {P : Finset (Finset B)}
    (hp : Partitions univ P) {J : Finset B} (hJ : J ∈ P) {x : B} (hx : x ∈ J) :
    block P x = J := by
  ext y
  constructor
  · intro h
    obtain ⟨K,hK,hy⟩ := mem_biUnion.mp h
    obtain ⟨hk,hxk⟩ := mem_filter.mp hK
    by_cases he : J = K
    · subst K; exact hy
    exact (disjoint_left.mp (hp.2.1 hJ hk he) hx hxk).elim
  · exact fun hy => mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hJ,hx⟩,hy⟩

omit [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I] in
theorem glue_inside (e : α ≃ Σ i, A i) (P : ∀ i, Finset (Finset (A i)))
    (hp : ∀ i, Partitions univ (P i)) (σ τ : ∀ i, S → Equiv.Perm (A i))
    (keep : ∀ i, ∀ J ∈ P i, ∀ s, Keeps (σ i s) (τ i s) J) (s : S) (a : α) :
    label e P (glue e τ s a) = label e P a := by
  obtain ⟨⟨i,x⟩, rfl⟩ := e.symm.surjective a
  have hx : x ∈ (P i).biUnion id := by rw [(hp i).1]; exact mem_univ _
  obtain ⟨J,hJ,hxJ⟩ := mem_biUnion.mp hx
  have hy : τ i s x ∈ J := ((keep i J hJ s).preserve x).mpr hxJ
  rw [glue_apply]
  simp only [label_apply, block_eq (hp i) hJ hy,
    block_eq (hp i) hJ (show x ∈ J from hxJ)]

omit [Fintype I] in
theorem fiber (e : α ≃ Σ i, A i) (P : ∀ i, Finset (Finset (A i)))
    (hp : ∀ i, Partitions univ (P i)) (i : I) (J : Finset (A i)) (hJ : J ∈ P i) :
    univ.filter (fun a => label e P a = ⟨i,J⟩) =
      J.image (fun x => e.symm ⟨i,x⟩) := by
  ext a
  obtain ⟨⟨k,x⟩, rfl⟩ := e.symm.surjective a
  simp only [mem_filter, mem_univ, true_and, label_apply]
  constructor
  · intro h
    have hk : k = i := congrArg Sigma.fst h
    subst k
    have hh : block (P i) x = J := by simpa using h
    have hx : x ∈ (P i).biUnion id := by rw [(hp i).1]; exact mem_univ _
    obtain ⟨K,hK,hxK⟩ := mem_biUnion.mp hx
    have he := (block_eq (hp i) hK (show x ∈ K from hxK)).symm.trans hh
    subst K
    exact mem_image.mpr ⟨x,hxK,rfl⟩
  · intro h
    obtain ⟨y,hy,equal⟩ := mem_image.mp h
    have hk : i = k := congrArg Sigma.fst (e.symm.injective equal)
    subst k
    have hh : y = x := by simpa using e.symm.injective equal
    subst y
    rw [block_eq (hp i) hJ hy]

/-- The original-weight bound on high-crossing pieces transfers unchanged
to the bad labels on the original atom type. -/
theorem bad_mass (e : α ≃ Σ i, A i) (w : α → ℝ) (P bad : ∀ i, Finset (Finset (A i)))
    (hp : ∀ i, Partitions univ (P i)) (sub : ∀ i, bad i ⊆ P i) :
    (∑ j ∈ univ.sigma bad, ∑ a ∈ univ.filter (fun a => label e P a = j), w a) =
      ∑ i, ∑ J ∈ bad i, ∑ x ∈ J, w (e.symm ⟨i,x⟩) := by
  rw [sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun J hJ => ?_
  rw [fiber e P hp i J (sub i hJ), sum_image]
  intro x _ y _ h
  simpa using e.symm.injective h


end Sec7.Across
