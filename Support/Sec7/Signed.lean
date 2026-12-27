import Support.Sec7.Words
import Support.Sec7.Rounding

/-! The signed-sum estimate by a deterministic two-choice argument. -/
noncomputable section
open Finset
namespace Sec7
open Resolution
variable {A ι S : Type*} [Ring A]

def signed (p : ι → A) (b : ι → Bool) := fun i => if b i then p i else -p i

lemma from_signs (q : A → ℝ) (q0 : q 0 = 0)
    (para : ∀ x y, q (x+y) + q (x-y) = 2*q x + 2*q y)
    (p : ι → A) (s : Finset ι) (R : ℝ)
    (h : ∀ b : ι → Bool, q (∑ i ∈ s, signed p b i) ≤ R) :
    ∑ i ∈ s, q (p i) ≤ R := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty => simpa [q0] using h (fun _ => true)
  | @insert i s hi ih =>
    rw [sum_insert hi, add_comm, ← le_sub_iff_add_le]
    apply ih
    intro b
    have hc (v : Bool) :
        q ((∑ j ∈ s, signed p b j) + (if v then p i else -p i)) ≤ R := by
      have he : ∑ j ∈ s, signed p (Function.update b i v) j = ∑ j ∈ s, signed p b j := by
        refine sum_congr rfl fun j hj => ?_
        have hn : j ≠ i := by rintro rfl; exact hi hj
        simp only [signed, Function.update_of_ne hn]
      have h' := h (Function.update b i v)
      rw [sum_insert hi, he, add_comm] at h'
      simpa [signed] using h'
    have hp := hc true
    have hm := hc false
    simp only [↓reduceIte, Bool.false_eq_true, ← sub_eq_add_neg] at hp hm
    linarith only [hp, hm, para (∑ j ∈ s, signed p b j) (p i)]

variable [StarRing A] [Fintype ι] [Fintype S] (t : Tr A) (g : S → A)

lemma bound_image (f : A →+ A) (p : ι → A) (R : ℝ)
    (h : ∀ b, t.Q (f (∑ i, signed p b i)) ≤ R) :
    ∑ i, t.Q (f (p i)) ≤ R := by
  refine from_signs (fun x => t.Q (f x)) (by simp) ?_ p univ R h
  intro x y
  simp only [map_add, map_sub]
  exact t.para _ _

lemma cost_para (x y : A) :
    cost t g (x+y) + cost t g (x-y) = 2*cost t g x + 2*cost t g y := by
  simp only [cost, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have ha : bracket (x+y) (g s) = bracket x (g s) + bracket y (g s) := by
    unfold bracket; noncomm_ring
  have hb : bracket (x-y) (g s) = bracket x (g s) - bracket y (g s) := by
    unfold bracket; noncomm_ring
  rw [ha, hb, t.para]

lemma bound_cost (f : A →+ A) (p : ι → A) (R : ℝ)
    (h : ∀ b, cost t g (f (∑ i, signed p b i)) ≤ R) :
    ∑ i, cost t g (f (p i)) ≤ R := by
  refine from_signs (fun x => cost t g (f x)) (by simp [cost, bracket]) ?_ p univ R h
  intro x y
  simp only [map_add, map_sub]
  exact cost_para t g _ _

theorem signed_leakage (hg : ∀ s, Un (g s)) (P : Resolution ι A) (ψ : A →+ A)
    (σ ρ : ℝ)
    (close : ∀ b, t.Q (P.sign b - ψ (P.sign b)) ≤ σ)
    (smooth : ∀ u, Un u → cost t g (ψ u) ≤ ρ)
    (w : ι → List S) (l : ℕ) (hl : ∀ i, (w i).length ≤ l) :
    ∑ i, t.Q (bracket (P.p i) (word g (w i))) ≤ 8 * σ + 2 * (l:ℝ)^2 * ρ := by
  have hi := bound_image t (AddMonoidHom.id A - ψ) P.p σ close
  have hc := bound_cost t g ψ P.p ρ (fun b => smooth _ (P.sign_unitary b))
  refine (leakage t g hg P.p (fun i => ψ (P.p i)) w l hl).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num))
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) (sq_nonneg _)))

end Sec7
