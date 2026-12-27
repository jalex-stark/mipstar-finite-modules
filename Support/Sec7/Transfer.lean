import Support.Sec7.Variance

/-!
One finite estimate for the choice-dependent matrix step.
'CenterBound' is an explicit analytic input for an entire unit ball.
It does not refer to pieces, to their number, or to the list of words.
-/
noncomputable section
open Finset
namespace Sec7
variable {A α ι S J : Type*} [Ring A] [StarRing A]
    [Fintype α] [Fintype ι] [Fintype S] [Fintype J]
    (E : Resolution α A) (P : Resolution ι A) (t : Tr A) (g : S → A)

/-- The intended predicate D is the unitary group of an internal algebra.
The inequality follows on paper by projecting to that algebra and then
averaging over D. The Lean theorem below assumes this uniform estimate. -/
def CenterBound (D : A → Prop) (d C : ℝ) : Prop :=
  ∀ x, (∀ y, t.Q (x * y) ≤ t.Q y) → ∀ R : ℝ,
    (∀ v, D v → t.Q (bracket v x) ≤ R) →
    E.realVariance t x ≤ d + C * cost t g x + R

lemma cost_swap (x y : A) : t.Q (bracket x y) = t.Q (bracket y x) :=
  t.Q_sub_swap _ _

theorem block_cost (w : J → A) (pick : ι → J) (hw : ∀ j, Un (w j))
    (θ : ℝ) (hθ : ∀ b, cost t g (P.sign b) ≤ θ) :
    cost t g (P.block fun i => w (pick i)) ≤ 8 * θ + 2 * ∑ j, cost t g (w j) := by
  have hp : ∑ i, cost t g (P.p i) ≤ θ := bound_cost t g (AddMonoidHom.id A) P.p θ hθ
  calc
    _ ≤ ∑ s, (8 * ∑ i, t.Q (bracket (P.p i) (g s)) +
              2 * ∑ j, t.Q (bracket (w j) (g s))) := by
      refine sum_le_sum (fun s _ => ?_)
      simp only [cost_swap t _ (g s)]
      exact P.central t (g s) w pick hw
    _ = 8 * ∑ i, cost t g (P.p i) + 2 * ∑ j, cost t g (w j) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      unfold cost
      rw [sum_comm (f := fun s i => t.Q (bracket (P.p i) (g s))),
        sum_comm (f := fun s j => t.Q (bracket (w j) (g s)))]
    _ ≤ _ := by linarith only [hp]

theorem block_comm (hg : ∀ s, Un (g s)) (v y : A)
    (hv : ∀ i, v * P.p i = P.p i * v) (σ ρ : ℝ)
    (near : t.Q (v-y) ≤ σ) (smooth : cost t g y ≤ ρ)
    (w : J → List S) (pick : ι → J) (l : ℕ) (hl : ∀ j, (w j).length ≤ l) :
    t.Q (bracket v (P.block fun i => word g (w (pick i)))) ≤
      72 * σ + 4 * (Fintype.card J:ℝ) * (l:ℝ)^2 * ρ := by
  let u i := word g (w (pick i))
  have hu (i) : Un (u i) := word_un _ hg _
  have hm : t.Q (bracket (v-y) (P.block u)) ≤ 4 * σ := by
    refine (t.minus _ _).trans ?_
    linarith only [near, P.contract_left t u hu (v-y), P.contract_right t u hu (v-y)]
  have he : bracket v (P.block u) =
      bracket (v-y) (P.block u) + bracket y (P.block u) := by
    unfold bracket; noncomm_ring
  change t.Q (bracket v (P.block u)) ≤ _
  rw [he]
  refine (t.plus _ _).trans ?_
  have hb := smoothed_central t g P hg y v hv w pick l hl
  rw [t.Q_sub_swap y v] at hb
  have hs := mul_le_mul_of_nonneg_left smooth
    (show (0:ℝ) ≤ 2 * (Fintype.card J:ℝ) * (l:ℝ)^2 from
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
  dsimp only [u] at hm ⊢
  linarith only [hm, hb, near, hs]

/-- Quantitative transfer for every adaptive choice of a word per piece.
All errors are squared. There is no dependence on the number of pieces
or on the smallest trace. The input C is fixed. -/
theorem transfer (hstar : ∀ x, t.τ (star x) = t.τ x)
    (he : ∀ a, 0 < E.mass t a) (piece : α → ι) (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (D : A → Prop) (d C : ℝ) (hC : 0 ≤ C) (center : CenterBound E t g D d C)
    (hsign : ∀ b, D (P.sign b)) (hunit : ∀ u, D u → Un u)
    (hcomm : ∀ v, D v → ∀ i, v * P.p i = P.p i * v)
    (hg : ∀ s, Un (g s)) (ψ : A →+ A) (σ ρ θ : ℝ)
    (initial : ∀ b, cost t g (P.sign b) ≤ θ)
    (close : ∀ v, D v → t.Q (v - ψ v) ≤ σ)
    (smooth : ∀ u, Un u → cost t g (ψ u) ≤ ρ)
    (w : J → List S) (pick : ι → J) (l : ℕ) (hl : ∀ j, (w j).length ≤ l) :
    let W := fun j => word g (w j)
    let B := P.block (fun i => W (pick i))
    t.Q (B - E.sign (fun a => Resolution.positive t (E.p a) (W (pick (piece a))))) ≤
      (8 * σ + 2 * (l:ℝ)^2 * ρ) +
      2 * (d + C * (8 * θ + 2 * ∑ j, cost t g (W j)) +
        (72 * σ + 4 * (Fintype.card J:ℝ) * (l:ℝ)^2 * ρ)) +
      (∑ j, t.Q (W j * W j - 1)) / 2 := by
  intro W B
  have hu (j) : Un (W j) := word_un g hg (w j)
  have hc (y) : t.Q (B*y) ≤ t.Q y := P.contract_left t _ (fun i => hu (pick i)) y
  have hh (v) (hv : D v) := block_comm P t g hg v (ψ v) (hcomm v hv) σ ρ
    (close v hv) (smooth v (hunit v hv)) w pick l hl
  have hv := center B hc _ hh
  have h0 : cost t g B ≤ 8 * θ + 2 * ∑ j, cost t g (W j) :=
    block_cost P t g W pick hu θ initial
  refine (E.assembled P t hstar he piece hle g hg ψ σ ρ (fun b => close _ (hsign b))
    smooth w pick l hl).trans ?_
  change 8 * σ + 2 * (l:ℝ)^2 * ρ + 2 * E.realVariance t B +
    (∑ j, t.Q (W j * W j - 1)) / 2 ≤ _
  linarith only [hv, mul_le_mul_of_nonneg_left h0 hC]
end Sec7
