import Support.Sec7.Rounding
import Support.Sec7.Collision
import Support.Sec7.Matching

/-! From approximate transport of *signs* in both directions to a matching.
The overlap is computed as a squared norm. No arbitrary scalar
approximant is needed in the hypothesis. -/
noncomputable section
open Finset
namespace Sec7.Resolution

variable {A α β : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype β]
  (E : Resolution α A) (F : Resolution β A) (t : Tr A)

def mass (a : α) := t.τ (E.p a)
def overlap (u : A) (a : α) (b : β) := t.Q (F.p b * u * E.p a)

lemma split_right (x : A) : ∑ a, t.Q (x * E.p a) = t.Q x := by
  rw [← E.Q_right t (fun _ => x), ← mul_sum, E.total, mul_one]

lemma rows (u : A) (hu : Un u) (a : α) :
    ∑ b, E.overlap F t u a b = E.mass t a := by
  simp only [overlap, mul_assoc, F.split, t.un_left hu]
  simp only [Tr.Q,
    (E.proj a).symm, (E.proj a).sq, mass]

lemma cols (u : A) (hu : Un u) (b : β) :
    ∑ a, E.overlap F t u a b = F.mass t b := by
  simp only [overlap, E.split_right, t.un_right hu]
  simp only [Tr.Q,
    (F.proj b).symm, (F.proj b).sq, mass]

lemma reverse (u : A) (a : α) (b : β) :
    E.overlap F t u a b = F.overlap E t (star u) b a := by
  unfold overlap
  rw [← t.Q_star, star_mul, star_mul, (E.proj a).symm, (F.proj b).symm, mul_assoc]

lemma sign_mul (s : α → Bool) (a : α) :
    E.sign s * E.p a = signedAtom (E.p a) (s a) := by
  have h := congrArg star (E.mul_sign s a)
  cases hsa : s a <;> simpa [star_mul, E.sign_star, (E.proj a).symm, signedAtom, hsa] using h

private lemma diff (x : A) (b c : Bool) :
    t.Q (signedAtom x b - signedAtom x c) =
      t.Q x * ((if b then (1:ℝ) else -1) - (if c then 1 else -1)) ^ 2 := by
  cases b <;> cases c <;>
    simp [signedAtom, Tr.Q, star_add, star_sub, sub_mul, mul_sub, add_mul,
      mul_add, map_sub, map_add] <;> ring

theorem transport (u : A) (s : α → Bool) (v : β → Bool) :
    t.Q (u * E.sign s - F.sign v * u) =
      Collision.distanceSq (E.overlap F t u) s (Collision.sign v) := by
  rw [← F.split]
  refine sum_congr rfl fun b _ => ?_
  rw [← E.split_right]
  refine sum_congr rfl fun a _ => ?_
  have he : F.p b * (u * E.sign s - F.sign v * u) * E.p a =
      signedAtom (F.p b * u * E.p a) (s a) - signedAtom (F.p b * u * E.p a) (v b) := by
    rw [mul_sub, sub_mul, ← mul_assoc (F.p b) u (E.sign s),
      mul_assoc _ (E.sign s), E.sign_mul, ← mul_assoc (F.p b) (F.sign v), F.mul_sign]
    cases s a <;> cases v b <;> simp [signedAtom]
  rw [he, diff]
  rfl

/-- The two uniform matrix approximation bounds imply both matching bounds
for exactly the same pair of maps. -/
theorem matrix_matching [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (u : A) (hu : Un u) (he : ∀ a, 0 < E.mass t a) (hf : ∀ b, 0 < F.mass t b)
    (ε δ : ℝ)
    (back : ∀ v, ∃ s, t.Q (star u * F.sign v - E.sign s * star u) ≤ ε)
    (forward : ∀ s, ∃ v, t.Q (u * E.sign s - F.sign v * u) ≤ δ) :
    ∃ (f : α → β) (g : β → α),
      (∀ a b, E.overlap F t u a b ≤ E.overlap F t u a (f a)) ∧
      (∀ b a, E.overlap F t u a b ≤ E.overlap F t u (g b) b) ∧
      (∑ a, ∑ b, if f a = b ∧ g b = a then 0 else E.overlap F t u a b) ≤ ε + δ ∧
      (∑ a, ∑ b, if f a = b ∧ g b = a then |E.mass t a - F.mass t b| else 0) ≤ ε + δ := by
  have hb (v : β → Bool) : ∃ y,
      Collision.distanceSq (fun b a => E.overlap F t u a b) v y ≤ ε := by
    obtain ⟨s, h⟩ := back v
    rw [F.transport] at h
    refine ⟨Collision.sign s, ?_⟩
    simp only [E.reverse F t u]
    exact h
  have hd (s : α → Bool) : ∃ y, Collision.distanceSq (E.overlap F t u) s y ≤ δ := by
    obtain ⟨v, h⟩ := forward s
    rw [E.transport] at h
    exact ⟨Collision.sign v, h⟩
  have h := Collision.matchingInputs _ _ _ he hf (E.rows F t u hu)
    (E.cols F t u hu) ε δ hb hd
  exact Matching.mutualMatching _ _ _ (fun _ _ => t.nn _) he hf
    (E.rows F t u hu) (E.cols F t u hu) ε δ h.1 h.2
end Sec7.Resolution
