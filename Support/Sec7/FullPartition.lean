import Support.Sec7.LocalGap

/-!
# Partition of every vertex of one finite permutation model

Restore the exceptional vertices as singletons. The final bound charges all
arcs crossing to or from those vertices and all cuts used by peeling.
-/

noncomputable section
open Finset
namespace Sec7.LocalGap
open Certificate Peel

variable {A : Type*} [Fintype A] [DecidableEq A]
    {w : A → A → ℝ} {q : ℝ}

private theorem singleton_out (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = q)
    (a : A) : outgoing w {a} ≤ q := by
  calc
    _ ≤ ∑ i, if i = a then (∑ j, w i j) else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hi : i = a
      · rw [if_pos hi]
        exact sum_le_sum fun j _ => by split <;> simp [hw]
      · simp [hi]
    _ = _ := by simp [hr]

private theorem rest_out (hw : ∀ i j, 0 ≤ w i j) (hc : ∀ j, ∑ i, w i j = q)
    (Z : Finset A) : outgoing w (univ \ Z) ≤ q * Z.card := by
  unfold outgoing
  rw [sum_comm]
  calc
    _ ≤ ∑ j, if j ∈ Z then (∑ i, w i j) else 0 := by
      apply sum_le_sum
      intro j _
      by_cases hj : j ∈ Z
      · rw [if_pos hj]
        exact sum_le_sum fun i _ => by split <;> simp [hw]
      · simp [hj]
    _ = _ := by simp [hc, mul_comm]

/-- Singletons have ambient expansion for any fixed h. -/
private theorem restore (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = q)
    (h : ℝ) (Z : Finset A) (P : Finset (Finset A)) (hp : Partitions (univ \ Z) P)
    (hex : ∀ J ∈ P, Expands (cut w) h J) :
    ∃ P' : Finset (Finset A), Partitions univ P' ∧ (∀ J ∈ P', Expands (cut w) h J) ∧
      ∑ J ∈ P', outgoing w J ≤ (∑ J ∈ P, outgoing w J) + q * Z.card := by
  induction Z using Finset.induction_on generalizing P with
  | empty => exact ⟨P, by simpa using hp, hex, by simp⟩
  | @insert a Z ha ih =>
    have fresh (J : Finset A) (hJ : J ∈ P) : a ∉ J := by
      intro h
      have hm : a ∈ P.biUnion id := mem_biUnion.mpr ⟨J, hJ, h⟩
      rw [hp.1] at hm
      exact (mem_sdiff.mp hm).2 (mem_insert_self _ _)
    have hnew : ({a} : Finset A) ∉ P := fun h => fresh _ h (mem_singleton_self _)
    have hp' : Partitions (univ \ Z) (insert {a} P) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [biUnion_insert, hp.1]
        ext b
        by_cases hb : b = a
        · simp [hb, ha]
        · simp [hb]
      · rw [coe_insert]
        exact hp.2.1.insert fun J hJ _ => disjoint_singleton_left.mpr (fresh J hJ)
      · rw [forall_mem_insert]
        exact ⟨singleton_nonempty _, hp.2.2⟩
    have hex' : ∀ J ∈ insert {a} P, Expands (cut w) h J := by
      rw [forall_mem_insert]
      refine ⟨?_, hex⟩
      intro Y _ hY
      rw [card_singleton] at hY
      have hz : Y.card = 0 := by omega
      rw [hz, Nat.cast_zero, mul_zero]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp [hw]
    obtain ⟨P', hp'', hex'', hcost⟩ := ih _ hp' hex'
    refine ⟨P', hp'', hex'', ?_⟩
    rw [sum_insert hnew] at hcost
    rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith only [hcost, singleton_out hw hr a]

/-- Uniform finite statement for a single bin. The only group-theoretic
hypothesis is a sum-of-squares certificate in the presented group algebra.
The permutations are arbitrary and need only pass the relator tests up to δ
moved vertices. The proof count is independent of the finite model. -/
theorem full_partition {S I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (π : FreeGroup S →* Equiv.Perm A) (u : I → FreeGroup S)
    (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    {R : Set (FreeGroup S)} {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}
    (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (K δ : ℕ) (hr : ∀ v ∈ R, err (π v) 1 ≤ δ) :
    let q := (Fintype.card I : ℝ)
    let r := Real.sqrt (1-κ)
    let h := q / (16 * ((1-r)⁻¹) ^ 2)
    let W := weight π u
    let M := (Fintype.card I + 1) ^ K * (proofCount R (residual R (lazyD u) κ z) * δ)
    ∃ P : Finset (Finset A), Partitions univ P ∧ (∀ J ∈ P, Expands (cut W) h J) ∧
      ∑ J ∈ P, outgoing W J ≤
        2 * q * (M : ℝ) + (4/3) * (16 * q * r ^ K) * (Fintype.card A : ℝ) := by
  intro q r h W M
  let Z := hood π u (bad π R (residual R (lazyD u) κ z)) K
  obtain ⟨P, hp, hex, hcost⟩ := partition π u σ hs hz hk hk' K
  obtain ⟨P', hp', hex', hcost'⟩ := restore (weight_nn π u) (row π u) h Z P hp hex
  refine ⟨P', hp', hex', ?_⟩
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hm : (Z.card : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr (exceptional_card π u hr _ K)
  have hc : ((univ \ Z).card : ℝ) ≤ (Fintype.card A : ℝ) :=
    Nat.cast_le.mpr (card_le_univ _)
  have hrest : outgoing W (univ \ Z) ≤ q * Z.card := rest_out (weight_nn π u) (col π u) Z
  have h1 := mul_le_mul_of_nonneg_left hm hq
  have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (4/3) * (16 * q * r ^ K) by positivity)
  change ∑ J ∈ P, outgoing W J ≤ outgoing W (univ \ Z) +
    (4/3) * (16 * q * r ^ K) * ((univ \ Z).card : ℝ) at hcost
  change ∑ J ∈ P', outgoing W J ≤ (∑ J ∈ P, outgoing W J) + q * Z.card at hcost'
  linarith only [h1, h2, hrest, hcost, hcost']


end Sec7.LocalGap
