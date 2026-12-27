import Support.TailCut
import Support.TailEdge

/-!
The finite, quantitative tail estimate on the actual set returned by Section 7.
Take B = sqrt (72/N), c = h/2. No dependence on the number of vertices.
-/
noncomputable section
open Finset Sec4.Characters Sec5.Selected
namespace RankTail
variable {G : Type} [Fintype G] {m : ℕ}

def rate (G : Type) [Fintype G] (h B : ℝ) :=
  (1024/3 * Fintype.card G * (2*B)) / (h/2)

def remainder (G : Type) [Fintype G] (h B ξ ε : ℝ) :=
  (1024/3 * Fintype.card G * (129*ε/B) + ξ) / (h/2)

def Geometry (q : Sample G) (F : q.α → Pair m → ℝ) (ε : ℝ) : Prop :=
  ∀ s, ∃ t : V m, Fixed q.P F (ε*q.P.card) (q.τ s) t ∧
    ∀ u, u ≠ 0 → Travels q.P F (ε*q.P.card) t u

theorem tail (q : Sample G) (F : q.α → Pair m → ℝ) {h ξ ε B : ℝ}
    (hm : 1 ≤ m) (hh : 0 < h) (he : 0 ≤ ε) (hb : 0 < B) (hb' : 72 ≤ N m * B^2)
    (expand : expands q h ξ) (hf : ∀ x ∈ q.P, ∀ a, 0 ≤ F x a ∧ F x a ≤ 1)
    (geo : Geometry q F ε)
    (small : (∑ x, μ q x * mean (F x)) ≤ 1/64) :
    (∑ x, μ q x * (if 1/16 ≤ mean (F x) then 1 else 0)) ≤
      rate G h B * (∑ x, μ q x * mean (F x)) + remainder G h B ξ ε := by
  let f := fun x => mean (F x)
  have nc : (0:ℝ) < q.P.card := Nat.cast_pos.mpr (card_pos.mpr q.ne)
  rw [weights, div_le_iff₀ nc] at small
  have sm : (∑ x ∈ q.P, f x) ≤ (q.P.card:ℝ)/64 := by
    unfold f
    linarith only [small]
  have hcut := cut_bound q f hh expand (fun x hx => (unit_mean (hf x hx)).1) sm
  have up (s : G) : (∑ x ∈ q.P, |f x ^ 2 - f (q.τ s x) ^ 2|) ≤
      2*B * (∑ x ∈ q.P, f x) + 129*(ε*q.P.card)/B := by
    obtain ⟨t,ht,hu⟩ := geo s
    exact edge hm (mul_nonneg he nc.le) hb hb' hf (q.keeps s) ht hu
  have hi := sum_le_sum (s := univ) (fun s _ => up s)
  rw [sum_const, nsmul_eq_mul, card_univ] at hi
  rw [count, weights, div_le_iff₀ nc]
  apply le_of_mul_le_mul_left _ (half_pos hh)
  refine hcut.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 1024/3))
    le_rfl).trans (le_of_eq ?_)
  unfold rate remainder f
  field_simp
  ring

end RankTail
