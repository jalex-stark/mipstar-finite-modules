import Support.ShortSelected
import Support.Sec7.Level

/-! Apply finite coarea to extension by zero off the selected component.
Everything uses the actual graph and expansion output of Section 7. -/
noncomputable section
open Finset Sec7 Sec7.Level Sec7.Complete Sec5.Selected
namespace RankTail

variable {G : Type} [Fintype G]

def sqOn (q : Sample G) (f : q.α → ℝ) (x : q.α) := if x ∈ q.P then (f x)^2 else 0

theorem on_piece (q : Sample G) (f : q.α → ℝ) :
    variation (arcs q.τ) (sqOn q f) =
      ∑ s, ∑ x ∈ q.P, |f x ^ 2 - f (q.τ s x) ^ 2| := by
  have inn (x : q.α) : (∑ y, arcs q.τ x y * |sqOn q f x - sqOn q f y|) =
      ∑ s, |sqOn q f x - sqOn q f (q.τ s x)| := by
    simp only [arcs,sum_mul]
    rw [sum_comm]
    simp
  unfold variation
  simp_rw [inn]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_subset (subset_univ q.P) (f := fun x => |sqOn q f x - sqOn q f (q.τ s x)|)
    (fun x _ hx => by simp [sqOn,q.keeps s x,hx])]
  exact sum_congr rfl fun x hx => by simp [sqOn,q.keeps s x,hx]

theorem cut_bound (q : Sample G) (f : q.α → ℝ) {h ξ : ℝ}
    (hh : 0 < h) (expand : expands q h ξ)
    (hf : ∀ x ∈ q.P, 0 ≤ f x)
    (small : (∑ x ∈ q.P, f x) ≤ (q.P.card:ℝ)/64) :
    (h/2) * ((q.P.filter fun x => 1/16 ≤ f x).card : ℝ) ≤
      (1024/3) * (∑ s, ∑ x ∈ q.P, |f x ^ 2 - f (q.τ s x) ^ 2|) + ξ * q.P.card := by
  obtain ⟨t,ht,ht',hc⟩ := coarea (arcs q.τ) (arcs_nn q.τ) (sqOn q f)
    (1/1024) (1/256) (by norm_num)
  let Y := above (sqOn q f) t
  have mem (x : q.α) : x ∈ Y ↔ x ∈ q.P ∧ t < (f x)^2 := by
    by_cases hx : x ∈ q.P
    · simp [Y, above, sqOn, hx]
    · simp [Y, above, sqOn, hx, show ¬ t < 0 by linarith]
  have sub : Y ⊆ q.P := fun x hx => ((mem x).mp hx).1
  have lower : (Y.card:ℝ)/32 ≤ ∑ x ∈ q.P, f x := by
    calc
      _ = ∑ _ ∈ Y, (1/32:ℝ) := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ Y, f x := by
        refine sum_le_sum fun x hx => ?_
        have hp := hf x (sub hx)
        have hs := ((mem x).mp hx).2
        nlinarith only [ht,hp,hs]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => hf x hx)
  have size : 2*Y.card ≤ q.P.card := by
    exact_mod_cast (show 2*(Y.card:ℝ) ≤ q.P.card by linarith only [lower,small])
  have inc : (q.P.filter fun x => 1/16 ≤ f x) ⊆ Y := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact (mem x).mpr ⟨hx, by nlinarith only [hx',ht']⟩
  have hcard : (0:ℝ) < q.P.card := Nat.cast_pos.mpr (card_pos.mpr q.ne)
  have hx := expand Y sub
  have sz := card_sdiff_add_card_eq_card sub
  rw [min_eq_left (by omega), sub_le_iff_le_add, div_le_iff₀ hcard,
      add_mul, div_mul_cancel₀ _ hcard.ne'] at hx
  rw [cut_displacement, on_piece] at hc
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inc))
    (half_pos hh).le).trans ?_
  unfold Y at hx ⊢
  linarith only [hx,hc]

def μ (q : Sample G) (x : q.α) : ℝ := if x ∈ q.P then 1 / q.P.card else 0

omit [Fintype G] in
theorem weights (q : Sample G) (f : q.α → ℝ) :
    (∑ x, μ q x * f x) = (∑ x ∈ q.P, f x) / q.P.card := by
  have h : univ.filter (fun x => x ∈ q.P) = q.P := by ext; simp
  simp only [μ,ite_mul, zero_mul, ← sum_filter, h, ← mul_sum]
  ring

omit [Fintype G] in
theorem count (q : Sample G) (f : q.α → ℝ) :
    (∑ x, μ q x * (if 1/16 ≤ f x then 1 else 0)) =
    ((q.P.filter fun x => 1/16 ≤ f x).card:ℝ) / q.P.card := by
  rw [weights, ← sum_filter]
  simp

end RankTail
