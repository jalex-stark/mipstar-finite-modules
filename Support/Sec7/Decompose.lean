import Support.Sec7.FullPartition
import Support.Sec7.Across

/-!
# From a common group-algebra certificate to a weighted family of pieces

The free-group maps are arbitrary finite permutation assignments. Positive and
negative letters are indexed separately. The constants depend only on the fixed
certificate, the alphabet, and the chosen number of smoothing steps.
-/

noncomputable section
open Finset
namespace Sec7.Decompose
open Certificate Peel Complete BinTransport

variable {S J : Type*}

/-- Formal generators and their formal inverses in the free group. -/
def signed (S : Type*) : S ⊕ S → FreeGroup S :=
  Sum.elim FreeGroup.of (fun s => (FreeGroup.of s)⁻¹)

theorem flip (i : S ⊕ S) :
    signed S (Equiv.sumComm S S i) = (signed S i)⁻¹ := by
  cases i with
  | inl s => rfl
  | inr s => exact (inv_inv (FreeGroup.of s)).symm

variable [Fintype S] [Fintype J]
    {R : Set (FreeGroup S)} {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

/-- The degree counts both formal letters even for abstract involutions. -/
def degree (S : Type*) [Fintype S] : ℝ := Fintype.card (S ⊕ S)

def expansionRate (S : Type*) [Fintype S] (κ : ℝ) : ℝ :=
  degree S / (16 * ((1 - Real.sqrt (1-κ))⁻¹) ^ 2)

/-- Cost per unit of weighted relator failure. -/
def coeff (R : Set (FreeGroup S)) (κ : ℝ) (z : J → MonoidAlgebra ℝ (PresentedGroup R))
    (K : ℕ) : ℝ :=
  2 * degree S *
    (((Fintype.card (S ⊕ S) + 1) ^ K *
      LocalGap.proofCount R (residual R (lazyD (signed S)) κ z) : ℕ) : ℝ)

/-- The part of the cost that decreases geometrically with K. -/
def tailCost (S : Type*) [Fintype S] (κ : ℝ) (K : ℕ) : ℝ :=
  (4/3) * (16 * degree S * Real.sqrt (1-κ) ^ K)

section Single
variable {A : Type*} [Fintype A] [DecidableEq A]

def generators (π : FreeGroup S →* Equiv.Perm A) (s : S) : Equiv.Perm A :=
  π (FreeGroup.of s)

omit [Fintype A] in
theorem graph_eq (π : FreeGroup S →* Equiv.Perm A) :
    LocalGap.weight π (signed S) = arcs (permutations (generators π)) := by
  have same : ∀ i, π (signed S i) = permutations (generators π) i := by
    intro i
    cases i with
    | inl s => rfl
    | inr s => exact map_inv π (FreeGroup.of s)
  funext x y
  simp only [LocalGap.weight, arcs, same]

/-- This is the per-bin input of Across.weighted, with raw numbers of failures
and the same real-valued coefficients in every bin, including tiny ones. -/
theorem localBound [Nonempty S] (π : FreeGroup S →* Equiv.Perm A)
    (hz : SOS R (lazyD (signed S)) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (K δ : ℕ) (hr : ∀ v ∈ R, LocalGap.err (π v) 1 ≤ δ) :
    ∃ P : Finset (Finset A), Partitions univ P ∧
      (∀ Y ∈ P, Expands (cut (arcs (permutations (generators π)))) (expansionRate S κ) Y) ∧
      (∑ Y ∈ P, outgoing (arcs (permutations (generators π))) Y) ≤
        coeff R κ z K * (δ : ℝ) + tailCost S κ K * (Fintype.card A : ℝ) := by
  obtain ⟨P, hp, hex, hc⟩ :=
    LocalGap.full_partition π (signed S) (Equiv.sumComm S S) flip hz hk hk' K δ hr
  rw [graph_eq π] at hex hc
  refine ⟨P, hp, hex, ?_⟩
  simpa only [coeff, tailCost, degree, Nat.cast_mul, mul_assoc] using hc

end Single

section Family
variable {I : Type*} {A : I → Type*} [Fintype I]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- A single additive expansion error ξ works for all eligible pieces.
The total error B is charged once, including both orientations of every edit. -/
def Result (π : ∀ i, FreeGroup S →* Equiv.Perm (A i))
    (w : ∀ i, A i → ℝ) (m : I → ℝ) (ρ h B ξ : ℝ) : Prop :=
  let σ := fun i => permutations (generators (π i))
  ∃ (P bad : ∀ i, Finset (Finset (A i))) (τ : ∀ i, S → Equiv.Perm (A i)),
    (∀ i, Partitions univ (P i)) ∧ (∀ i, bad i ⊆ P i) ∧
    (∀ i, ∀ Y ∈ P i, ∀ s, Keeps (σ i s) (permutations (τ i) s) Y) ∧
    (∑ i, m i * edits (σ i) (permutations (τ i)) univ) ≤ B ∧
    (∑ i, Across.changeMass (w i) (σ i) (permutations (τ i))) ≤ ρ * B ∧
    (∑ i, ∑ Y ∈ bad i, ∑ x ∈ Y, w i x) ≤ ρ * B / ξ ∧
    (∀ i, ∀ Y ∈ P i, Y ∉ bad i →
      outgoing (arcs (σ i)) Y ≤ ξ * Y.card ∧
      ∀ T ⊆ Y, (h / 2) * (min T.card (Y \ T).card : ℕ) / Y.card - ξ ≤
        (∑ s, displacement (τ i s) T) / Y.card)

variable [Nonempty S]

/-- Only the mean-weighted sum of the raw counts matters. No separate
smallness hypothesis is required in any bin. -/
theorem decompose (π : ∀ i, FreeGroup S →* Equiv.Perm (A i))
    (hz : SOS R (lazyD (signed S)) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (K : ℕ) (δ : I → ℕ) (hr : ∀ i, ∀ v ∈ R, LocalGap.err (π i v) 1 ≤ δ i)
    (w : ∀ i, A i → ℝ) (m : I → ℝ) (ρ e ξ : ℝ)
    (hm : ∀ i, 0 ≤ m i) (htotal : (∑ i, m i * (Fintype.card (A i) : ℝ)) = 1)
    (hρ : 0 ≤ ρ) (hw : ∀ i x, w i x ≤ ρ * m i) (hξ : 0 < ξ)
    (he : (∑ i, m i * (δ i : ℝ)) ≤ e) :
    Result π w m ρ (expansionRate S κ) (coeff R κ z K * e + tailCost S κ K) ξ := by
  have hC : 0 ≤ coeff R κ z K := by unfold coeff degree; positivity
  exact Across.weighted (fun i => generators (π i)) w m (fun i => (δ i : ℝ))
    ρ (expansionRate S κ) (coeff R κ z K) (tailCost S κ K) e ξ hm htotal hρ hw hξ hC he
    (fun i => localBound (π i) hz hk hk' K (δ i) (hr i))

/-- A bound per defining relator suffices. The sum over relators is taken
before the local-to-global estimate. This includes the empty presentation. -/
theorem fromRelators [Fintype R] (π : ∀ i, FreeGroup S →* Equiv.Perm (A i))
    (hz : SOS R (lazyD (signed S)) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (K : ℕ) (w : ∀ i, A i → ℝ) (m : I → ℝ) (ρ ξ : ℝ)
    (hm : ∀ i, 0 ≤ m i) (htotal : (∑ i, m i * (Fintype.card (A i) : ℝ)) = 1)
    (hρ : 0 ≤ ρ) (hw : ∀ i x, w i x ≤ ρ * m i) (hξ : 0 < ξ)
    (e : R → ℝ) (he : ∀ v : R, (∑ i, m i * (LocalGap.err (π i v.val) 1 : ℝ)) ≤ e v) :
    Result π w m ρ (expansionRate S κ) (coeff R κ z K * (∑ v, e v) + tailCost S κ K) ξ := by
  let δ (i : I) := ∑ v : R, LocalGap.err (π i v.val) 1
  have hr : ∀ i, ∀ v ∈ R, LocalGap.err (π i v) 1 ≤ δ i := by
    intro i v hv
    exact single_le_sum (f := fun r : R => LocalGap.err (π i r.val) 1)
      (fun _ _ => Nat.zero_le _) (mem_univ (⟨v,hv⟩ : R))
  refine decompose π hz hk hk' K δ hr w m ρ _ ξ hm htotal hρ hw hξ ?_
  simp only [δ, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun v _ => he v

end Family

end Sec7.Decompose

namespace Sec7.Decompose
open BinTransport Certificate

variable {S I α : Type*} {A : I → Type*}

/-- A list of signed letters represents a word in the free group. -/
def asFree (w : List (S ⊕ S)) : FreeGroup S := (w.map (signed S)).prod

theorem word_apply (π : ∀ i, FreeGroup S →* Equiv.Perm (A i))
    (e : α ≃ Σ i, A i) (i : I) (x : A i) (w : List (S ⊕ S)) :
    permWord (Across.glue e (fun j => generators (π j))) w (e.symm ⟨i,x⟩) =
      e.symm ⟨i, π i (asFree w) x⟩ := by
  induction w with
  | nil => simp [permWord, action, asFree]
  | cons s w ih =>
    let σ := Across.glue e (fun j => generators (π j))
    change permutations σ s (permWord σ w (e.symm ⟨i,x⟩)) = _
    rw [ih]
    have hw : asFree (s :: w) = signed S s * asFree w := by simp [asFree]
    rw [hw, map_mul, Equiv.Perm.mul_apply]
    cases s with
    | inl a => exact Across.glue_apply e (fun j => generators (π j)) a i _
    | inr a =>
      change (σ a).symm _ = e.symm ⟨i, π i ((FreeGroup.of a)⁻¹) _⟩
      apply (σ a).injective
      rw [Equiv.apply_symm_apply, map_inv]
      unfold σ
      rw [Across.glue_apply]
      simp [generators]

variable [Fintype I] [Fintype α] [DecidableEq α] [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- The original permutation realization estimates moved mass exactly in
the form needed by the per-relator hypothesis. -/
theorem moved_eq (π : ∀ i, FreeGroup S →* Equiv.Perm (A i))
    (e : α ≃ Σ i, A i) (wt : α → ℝ) (m : I → ℝ)
    (hw : ∀ i x, wt (e.symm ⟨i,x⟩) = m i) (w : List (S ⊕ S)) :
    moved wt (permWord (Across.glue e (fun j => generators (π j))) w) =
      ∑ i, m i * (LocalGap.err (π i (asFree w)) 1 : ℝ) := by
  rw [moved, ← e.symm.bijective.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  have card : (LocalGap.err (π i (asFree w)) 1 : ℝ) =
      ∑ x, if π i (asFree w) x ≠ x then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp only [LocalGap.err, Equiv.Perm.one_apply, sum_const, nsmul_eq_mul, mul_one]
  rw [card, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [word_apply, hw]
  by_cases h : π i (asFree w) x = x <;> simp [h]

end Sec7.Decompose

namespace Sec7.Decompose
open BinTransport Certificate

variable {S J I α M : Type*} [Fintype S] [Nonempty S] [Fintype J] [Ring M] [StarRing M]
    {A : I → Type*} [Fintype I] [Fintype α] [DecidableEq α]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {R : Set (FreeGroup S)} [Fintype R] {κ : ℝ}
    {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

/-- Feed the matrix sign realization directly into the finite decomposition.
The identification e supplies the original bins. All distortion and relator
bounds are then computed from the one realization and the certificate. -/
theorem fromRealization (π : ∀ i, FreeGroup S →* Equiv.Perm (A i))
    (hz : SOS R (lazyD (signed S)) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (K : ℕ) (ξ : ℝ) (hξ : 0 < ξ)
    (E : Resolution α M) (t : Tr M) (hone : t.τ 1 = 1)
    (u : S → M) (d r shift : ℝ) (e : α ≃ Σ i, A i)
    (realized : Realization E t u d r shift (Across.glue e (fun i => generators (π i))))
    (m : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hbin : ∀ i x, Bins.mean (Bins.grid (E.mass t) d shift) (E.mass t)
      (e.symm ⟨i,x⟩) = m i)
    (rel : R → List (S ⊕ S)) (hr : ∀ v, asFree (rel v) = v.val) :
    let err := ∑ v, Real.exp d *
      (((rel v).length : ℝ)^2 * (4 * r) + 4 * t.Q (word (letters u) (rel v) - 1))
    Result π (fun i x => E.mass t (e.symm ⟨i,x⟩)) m (Real.exp d) (expansionRate S κ)
      (coeff R κ z K * err + tailCost S κ K) ξ := by
  intro err
  have total : (∑ i, m i * (Fintype.card (A i) : ℝ)) = 1 := by
    have h := realized.total.trans hone
    rw [← e.symm.bijective.sum_comp, Fintype.sum_sigma] at h
    simpa only [hbin, sum_const, card_univ, nsmul_eq_mul, mul_comm] using h
  have hweight (i : I) (x : A i) : E.mass t (e.symm ⟨i,x⟩) ≤ Real.exp d * m i := by
    rw [← hbin i x]
    exact (realized.distortion _).2
  refine fromRelators π hz hk hk' K _ m _ ξ hm total (Real.exp_pos d).le hweight hξ
    (fun v => Real.exp d *
      (((rel v).length : ℝ)^2 * (4 * r) + 4 * t.Q (word (letters u) (rel v) - 1))) ?_
  intro v
  have h := realized.meanMoved (rel v)
  rw [moved_eq π e _ m hbin, hr] at h
  exact h

end Sec7.Decompose
