import Support.Sec7.Products
import Support.Sec7.Overlap

/-! A finite alternative to lifting limiting central signs.
The only remaining approximation parameter in 'assembled' is the real
central variance. In matrices this is the squared distance from the
Hermitian part to the real linear span of the atoms. -/
noncomputable section
open Finset
namespace Sec7.Resolution

variable {A α ι S J : Type*} [Ring A] [StarRing A]
    [Fintype α] [Fintype ι] [Fintype S] [Fintype J]
    (E : Resolution α A) (P : Resolution ι A) (t : Tr A)

/-- Splitting off the part supported in p on the left. -/
lemma pythagoras {p : A} (hp : Proj p) (x : A) :
    t.Q (x - p*x) = t.Q x - t.Q (p*x) := by
  simp only [Tr.Q, star_sub, star_mul, hp.symm, sub_mul, mul_sub, ← mul_assoc,
    mul_assoc (star x) p p, hp.sq, map_sub]
  ring

lemma deficit (u : ι → A) (hu : ∀ i, Un (u i)) :
    t.τ 1 - t.Q (P.block u) ≤ ∑ i, t.Q (bracket (P.p i) (u i)) := by
  have e : t.τ 1 = ∑ i, t.τ (P.p i) := by rw [← map_sum, P.total]
  rw [e, P.Q_block, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := t.proj_right (P.proj i) (bracket (P.p i) (u i))
  have hs : bracket (P.p i) (u i) * P.p i =
      -(u i * P.p i - P.p i * (u i * P.p i)) := by
    rw [bracket, sub_mul, mul_assoc, mul_assoc, (P.proj i).sq, neg_sub]
  rw [hs, t.Q_neg, pythagoras t (P.proj i), t.un_left (hu i)] at h
  simpa only [Tr.Q, (P.proj i).symm, (P.proj i).sq, mul_assoc] using h

lemma atom_loss (hstar : ∀ x, t.τ (star x) = t.τ x) (x e : A) (he : Proj e)
    (b : Bool) :
    t.Q (e * x - signedAtom e b) =
      t.Q (e*x) + t.τ e - 2 * (if b then t.τ (e*x) else -t.τ (e*x)) := by
  have hc : t.τ (star (e * x) * e) = t.τ (e * x) := by
    rw [← hstar, star_mul, he.symm, star_star, ← mul_assoc, he.sq]
  have hd : t.τ (star e * (e * x)) = t.τ (e * x) := by
    rw [he.symm, ← mul_assoc, he.sq]
  have hee : t.τ (star e * e) = t.τ e := by rw [he.symm, he.sq]
  cases b <;> simp only [signedAtom, Bool.false_eq_true, ↓reduceIte, Tr.Q, star_sub,
    star_neg, sub_mul, mul_sub, neg_mul, mul_neg, map_neg, map_sub, hc, hd, hee] <;> ring

lemma trace_cap (hstar : ∀ x, t.τ (star x) = t.τ x)
    (x e : A) (he : Proj e) (hx : t.Q (e*x) ≤ t.τ e) :
    |t.τ (e*x)| ≤ t.τ e := by
  have hn (b) := t.nn (e*x - signedAtom e b)
  simp only [atom_loss t hstar _ _ he] at hn
  apply abs_le.mpr
  constructor <;> have hi := hn false <;> have hj := hn true <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hi hj <;> linarith

def realVariance (x : A) :=
  t.Q x - t.Q (star x - x) / 4 - ∑ a, (t.τ (E.p a * x)) ^ 2 / E.mass t a

theorem round_estimate (hstar : ∀ x, t.τ (star x) = t.τ x)
    (he : ∀ a, 0 < E.mass t a) (x : A) (hx : ∀ a, t.Q (E.p a * x) ≤ E.mass t a) :
    t.Q (x - E.sign (fun a => positive t (E.p a) x)) ≤
      (t.τ 1 - t.Q x) + 2 * E.realVariance t x + t.Q (star x - x) / 2 := by
  have hcap (a) : (t.τ (E.p a * x)) ^ 2 / E.mass t a ≤ |t.τ (E.p a*x)| := by
    have h := trace_cap t hstar x _ (E.proj a) (hx a)
    rw [div_le_iff₀ (he a), ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hsum : t.Q (x - E.sign (fun a => positive t (E.p a) x)) =
      t.Q x + t.τ 1 - 2 * ∑ a, |t.τ (E.p a*x)| := by
    rw [E.Q_sub_sign, ← E.split t x, ← E.total, map_sum, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [atom_loss t hstar x _ (E.proj a)]
    by_cases hi : 0 ≤ t.τ (E.p a*x)
    · simp [positive, hi, abs_of_nonneg hi]
    · simp [positive, hi, abs_of_neg (lt_of_not_ge hi)]
  rw [hsum, realVariance]
  linarith only [sum_le_sum (s := univ) (fun a _ => hcap a)]

/-- Uniform bound for the predetermined table given the real central variance.
Only the word errors are multiplied by the length or summed over labels. -/
theorem assembled (hstar : ∀ x, t.τ (star x) = t.τ x)
    (he : ∀ a, 0 < E.mass t a) (piece : α → ι) (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (g : S → A) (hg : ∀ s, Un (g s)) (ψ : A →+ A) (σ ρ : ℝ)
    (close : ∀ b, t.Q (P.sign b - ψ (P.sign b)) ≤ σ)
    (smooth : ∀ u, Un u → cost t g (ψ u) ≤ ρ)
    (w : J → List S) (pick : ι → J) (l : ℕ) (hl : ∀ j, (w j).length ≤ l) :
    let W := fun j => word g (w j)
    let B := P.block (fun i => W (pick i))
    t.Q (B - E.sign (fun a => positive t (E.p a) (W (pick (piece a))))) ≤
      8 * σ + 2 * (l:ℝ)^2 * ρ + 2 * E.realVariance t B +
        (∑ j, t.Q (W j * W j - 1)) / 2 := by
  intro W B
  have hu (j) : Un (W j) := word_un g hg (w j)
  have hc (a) : t.Q (E.p a * B) ≤ E.mass t a := by
    refine (P.contract_right t _ (fun i => hu (pick i)) _).trans ?_
    simp only [Tr.Q, (E.proj a).symm, (E.proj a).sq, mass, le_refl]
  refine (E.predetermined_nearest P t hstar piece hle W pick _).trans
    ((E.round_estimate t hstar he B hc).trans ?_)
  have hd : t.τ 1 - t.Q B ≤ 8 * σ + 2 * (l:ℝ)^2 * ρ :=
    (P.deficit t _ (fun i => hu (pick i))).trans
      (signed_leakage t g hg P ψ σ ρ close smooth (fun i => w (pick i)) l
        (fun i => hl (pick i)))
  have hs : t.Q (star B - B) ≤ ∑ j, t.Q (W j * W j - 1) := P.self_defect t W pick hu
  linarith only [hd, hs]
end Sec7.Resolution
