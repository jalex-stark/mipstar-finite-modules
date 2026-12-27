import Support.Sec7.Certificate

/-!
# Exceptional vertices of a finite permutation model

The coefficient support and proof lengths are fixed by the presentation
and the certificate. The size estimate is in counting measure for one bin.
-/

noncomputable section
open Finset
namespace Sec7.LocalGap
open Certificate

variable {S A I : Type*} [Fintype A] [DecidableEq A]

/-- Unnormalized Hamming distance. -/
def err (p q : Equiv.Perm A) : ℕ := (univ.filter fun a => p a ≠ q a).card

theorem err_triangle (p q r : Equiv.Perm A) : err p r ≤ err p q + err q r := by
  unfold err
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
  by_cases h : p x = q x
  · exact .inr (fun he => hx (h.trans he))
  · exact .inl h

theorem err_left (r p q : Equiv.Perm A) : err (r * p) (r * q) = err p q := by
  simp only [err, Equiv.Perm.mul_apply, ne_eq, Equiv.apply_eq_iff_eq]

theorem err_right (r p q : Equiv.Perm A) : err (p * r) (q * r) = err p q := by
  have h := Equiv.sum_comp r (fun x => if p x ≠ q x then (1 : ℕ) else 0)
  simpa only [sum_boole, Nat.cast_id] using h

theorem err_inv (p : Equiv.Perm A) : err p⁻¹ 1 = err p 1 := by
  rw [← err_right p p⁻¹ 1, inv_mul_cancel, one_mul]
  simp only [err, ne_comm]

variable (π : FreeGroup S →* Equiv.Perm A)
    {R : Set (FreeGroup S)} {δ : ℕ}

/-- Count failures of each fixed relation consequence by its derivation length. -/
theorem moved_bound (hr : ∀ u ∈ R, err (π u) 1 ≤ δ)
    {u : FreeGroup S} {m : ℕ} (d : Derivation R u m) : err (π u) 1 ≤ m * δ := by
  induction d with
  | one => simp [err]
  | rel h => simpa using hr _ h
  | @mul u v m n _ _ hu hv =>
    rw [map_mul, Nat.add_mul]
    have ht := err_triangle (π u * π v) (1 * π v) 1
    rw [err_right, one_mul] at ht
    exact ht.trans (Nat.add_le_add hu hv)
  | inv _ ih =>
    rw [map_inv, err_inv]
    exact ih
  | @conj u m g _ ih =>
    have h := err_right (π g)⁻¹ (π g * π u) (π g * 1)
    rw [err_left, mul_one, mul_inv_cancel] at h
    rw [map_mul, map_inv, map_mul, h]
    exact ih

/-- All words of the residual agree with their chosen quotient representatives
on points outside this set. -/
def bad (R : Set (FreeGroup S)) (f : MonoidAlgebra ℝ (FreeGroup S)) : Finset A :=
  f.support.biUnion fun u =>
    univ.filter fun x => π u x ≠ π (rep R (PresentedGroup.mk R u)) x

/-- The constant is independent of the model and its size. -/
def proofCount (R : Set (FreeGroup S)) (f : MonoidAlgebra ℝ (FreeGroup S)) : ℕ :=
  ∑ u ∈ f.support, steps R u

theorem bad_card (hr : ∀ u ∈ R, err (π u) 1 ≤ δ)
    (f : MonoidAlgebra ℝ (FreeGroup S)) : (bad π R f).card ≤ proofCount R f * δ := by
  rw [proofCount, sum_mul]
  refine card_biUnion_le.trans (sum_le_sum fun u _ => ?_)
  let v := rep R (PresentedGroup.mk R u)
  change err (π u) (π v) ≤ _
  have h := moved_bound π hr (steps_spec R u)
  rw [← err_right (π v)⁻¹, mul_inv_cancel, ← map_inv, ← map_mul]
  exact h

variable [Fintype I] (u : I → FreeGroup S)

/-- Grow a set by a single layer of preimages, retaining every old point.
This orientation agrees with the action on functions by inverse substitution. -/
def enlarge (B : Finset A) : Finset A :=
  B ∪ univ.biUnion (fun i => B.image (π (u i)).symm)

def hood (B : Finset A) : ℕ → Finset A
  | 0 => B
  | n + 1 => enlarge π u (hood B n)

omit [Fintype A] in
theorem hood_mono (B : Finset A) {m n : ℕ} (h : m ≤ n) :
    hood π u B m ⊆ hood π u B n := by
  induction n, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ n _ ih =>
    rw [hood]
    exact ih.trans subset_union_left

omit [Fintype A] in
theorem hood_card (B : Finset A) (n : ℕ) :
    (hood π u B n).card ≤ (Fintype.card I + 1) ^ n * B.card := by
  induction n with
  | zero => simp [hood]
  | succ n ih =>
    let D := hood π u B n
    have he : (univ.biUnion fun i => D.image (π (u i)).symm).card ≤
        Fintype.card I * D.card := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ : I, D.card := sum_le_sum fun _ _ => card_image_le
        _ = _ := by simp
    rw [hood, enlarge]
    refine (card_union_le _ _).trans ((Nat.add_le_add (le_refl _) he).trans ?_)
    change D.card + Fintype.card I * D.card ≤ _
    calc
      _ = (Fintype.card I + 1) * D.card := by ring
      _ ≤ (Fintype.card I + 1) * ((Fintype.card I + 1) ^ n * B.card) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem exceptional_card (hr : ∀ v ∈ R, err (π v) 1 ≤ δ)
    (f : MonoidAlgebra ℝ (FreeGroup S)) (K : ℕ) :
    (hood π u (bad π R f) K).card ≤
      (Fintype.card I + 1) ^ K * (proofCount R f * δ) :=
  (hood_card π u _ _).trans (Nat.mul_le_mul_left _ (bad_card π hr f))


end Sec7.LocalGap
