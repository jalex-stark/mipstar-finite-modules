import Support.ImproveBounds
import Support.TailModes

/-! Use the same rank sampler and the same expansion constant for both
statistics. All labels, vertices and operations are the selected finite ones. -/
noncomputable section
open Finset Sec4 Sec4.Characters Sec5.Selected Sec5.Tables RankTail
namespace Improve
variable {G C B D : Type} [Fintype G] {q : Sample G} {m : ℕ}

lemma mean_add {α : Type} {P : Finset α} (x : Table (V m) P) (i : α) :
    mean (addF x i) = Decode.e (row x i) := by
  unfold mean Decode.e
  rw [Fintype.sum_prod_type]
  rfl

lemma mean_dif {α : Type} {P : Finset α} (x y : Table (V m) P) (i : α) :
    mean (diffF x y i) = Decode.dist (row x i) (row y i) := by
  unfold mean Decode.dist
  rw [Fintype.sum_prod_type]
  simp only [diffF, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  change N m * _ / N m ^ 2 = _ / N m
  have h := RankTail.pos m
  field_simp

def extra (G : Type) [Fintype G] (m : ℕ) (h b ξ ε : ℝ) :=
  |remainder G h b ξ (N m * ε)| + |remainder G h b ξ (2*(N m * ε))|

theorem extra_nn (G : Type) [Fintype G] (m : ℕ) (h b ξ ε : ℝ) :
    0 ≤ extra G m h b ξ ε := add_nonneg (abs_nonneg _) (abs_nonneg _)

variable {J : Family m q → Family m q} {h b ξ ε : ℝ}

theorem two_tails (K : Coordinates q m) (hm : 1 ≤ m) (hh : 0 < h)
    (he : 0 ≤ ε) (hb : 0 < b) (hb' : 72 ≤ N m * b^2)
    (expand : expands q h ξ) (moves : ∀ x, Moves K (J x) ε) :
    Tails J (rate G h b) (extra G m h b ξ ε) := by
  have hn := (RankTail.pos m).le
  constructor
  · intro x small
    have aux := tail q (addF (J x)) hm hh (mul_nonneg hn he) hb hb' expand
      (fun i _ => addF_bounds (J x) i) (add_geometry K he (moves x))
    simp only [mean_add] at aux
    refine (aux small).trans (add_le_add le_rfl ?_)
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · intro x y small
    have aux := tail q (diffF (J x) (J y)) hm hh
      (mul_nonneg (by norm_num) (mul_nonneg hn he)) hb hb' expand
      (fun i _ => diffF_bounds (J x) (J y) i) (diff_geometry K he (moves x) (moves y))
    simp only [mean_dif] at aux
    refine (aux small).trans (add_le_add le_rfl ?_)
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))

variable [Fintype C] [Fintype B] {R : Rules (V m) C B D (G ⊕ G)}
  {M H η : ℝ}

/-- Section 4 with its sampler, graph cut, and table metrics specialized to
the exact counting piece supplied in Section 7. -/
theorem piece_bounds (K : Coordinates q m) (hm : 1 ≤ m) (hh : 0 < h)
    (he : 0 ≤ ε) (hb : 0 < b) (hb' : 72 ≤ N m * b^2)
    (expand : expands q h ξ) (moves : ∀ x, Moves K (J x) ε)
    (p : Projection chi R (Sec7.BinTransport.permutations q.τ) J M H η)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (ha : rate G h b ≤ 1/2) (hc : 6*M*rate G h b ≤ 1/2) :
    FiniteClusters.Bounds (cost R q) (fun y : Image J => eps y.val)
      (pick J) Image.val (1/10000) (1/64)
      (factor (N m) M H) (slack (N m) M H η (extra G m h b ξ ε)) :=
  bounds (characters m) p (two_tails K hm hh he hb hb' expand moves)
    hM hH hη (extra_nn G m h b ξ ε) ha hc

end Improve
