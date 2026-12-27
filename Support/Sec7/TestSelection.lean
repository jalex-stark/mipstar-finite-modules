import Support.Sec7.Extract
import Support.Sec7.Transfer

/-! Pass from unrounded products to the conditional error on one piece.
A slot is either a word or a fixed unitary implementing a conjugation.
The last error covers implementing the fixed conjugations by permutations.
-/
noncomputable section
open Finset
namespace Sec7
open Slot

variable {A α I J T : Type*} [Ring A] [StarRing A] [Fintype I]
    (P : Resolution I A) (t : Tr A)

/-- A fixed conjugating word only needs a signed-sum commutator estimate. -/
lemma fixed_slot (x : A) (hx : Un x) (pick : I → J) (r : ℝ)
    (h : ∀ b, t.Q (bracket (P.sign b) x) ≤ r) :
    Good P t pick r ⟨fun _ => x, x⟩ := by
  let f : A →+ A := {
    toFun := fun y => bracket y x
    map_zero' := by simp [bracket]
    map_add' := by intro a b; unfold bracket; noncomm_ring }
  have hc : ∑ i, t.Q (bracket (P.p i) x) ≤ r := bound_image t f P.p r h
  refine ⟨fun _ => hx, hx, ?_, hc⟩
  change t.Q (x - P.block (fun _ => x)) ≤ r
  rw [t.Q_sub_swap]
  exact (P.fixed t x).trans hc

/-- A variable word slot uses the two estimates 'signed_leakage' and
'transfer'. No relation among the choices for distinct pieces is needed. -/
lemma word_slot {S : Type*} [Fintype S] (g : S → A) (hg : ∀ s, Un (g s))
    (ψ : A →+ A) (σ ρ : ℝ)
    (close : ∀ b, t.Q (P.sign b - ψ (P.sign b)) ≤ σ)
    (smooth : ∀ u, Un u → cost t g (ψ u) ≤ ρ)
    (w : J → List S) (pick : I → J) (l : ℕ) (hl : ∀ j, (w j).length ≤ l)
    (r : ℝ) (budget : 8*σ + 2*(l:ℝ)^2*ρ ≤ r)
    {B : Type*} [Fintype B] (E : Resolution B A) (s : B → Bool)
    (approx : t.Q (P.block (fun i => word g (w (pick i))) - E.sign s) ≤ r) :
    Good P t pick r ⟨fun j => word g (w j), E.sign s⟩ := by
  refine ⟨fun j => word_un _ hg _, E.sign_unitary _, ?_,
    (signed_leakage t g hg P ψ σ ρ close smooth (fun i => w (pick i)) l
      (fun i => hl (pick i))).trans budget⟩
  exact (t.Q_sub_swap _ _).le.trans approx

lemma compare_products [Fintype J] (pick : I → J) (r : ℝ)
    (lhs rhs : List (Slot J A))
    (hl : ∀ z ∈ lhs, Good P t pick r z) (hr : ∀ z ∈ rhs, Good P t pick r z)
    (L R : A) :
    t.Q (L - R) ≤
      4 * (t.Q (L - repProd lhs) + t.Q (R - repProd rhs)) +
      8 * (loss lhs.length + loss rhs.length) * r +
      4 * ∑ j, t.Q (actualProd lhs j - actualProd rhs j) := by
  have he : L - R = ((L - repProd lhs) - (R - repProd rhs)) +
      (repProd lhs - repProd rhs) := by abel
  rw [he]
  refine (t.plus _ _).trans ?_
  linarith only [tests P t pick lhs rhs r hl hr, t.minus (L - repProd lhs) (R - repProd rhs)]

namespace Extract
variable [DecidableEq I] [Fintype α] [Fintype T] {S : T → Type*} [∀ u, Fintype (S u)]

/-- Each type has a list of slots on each side. A uniform budget is
charged for implementing the two diagonal products, replacing each slot,
and summing global test errors. The conclusion uses trace weights. -/
theorem from_products (E : Resolution α A) (piece : α → I)
    (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (x j : A) (hj : Un j) (b : α → Bool)
    (hflip : t.Q (j * x * star j + x) ≤ 1 / 64)
    (hround : t.Q (P.block (fun _ => x) - E.sign b) ≤ 1 / 256)
    (bad : Finset I) (hbad : (∑ i ∈ bad, t.τ (P.p i)) ≤ 1 / 8)
    (L R : ∀ u, S u → α → Bool) (ε : T → ℝ) (hε : ∀ u, 0 ≤ ε u)
    (h : ∀ u (pick : I → S u),
      ∃ (ls rs : List (Slot (S u) A)) (r : ℝ),
        (∀ z ∈ ls, Good P t pick r z) ∧ (∀ z ∈ rs, Good P t pick r z) ∧
        4 * (t.Q (E.sign (fun a => L u (pick (piece a)) a) - repProd ls) +
             t.Q (E.sign (fun a => R u (pick (piece a)) a) - repProd rs)) +
        8 * (loss ls.length + loss rs.length) * r +
        4 * ∑ k, t.Q (actualProd ls k - actualProd rs k) ≤ ε u) :
    ∃ i, i ∉ bad ∧ 0 < t.τ (P.p i) ∧ 1 / 4 ≤ conditional E P t piece b i ∧
      ∀ u k, conditional E P t piece (fun a => decide (L u k a = R u k a)) i ≤
        2 * ∑ v, ε v := by
  refine from_sign E P t piece hstar hone hle x j hj b hflip hround bad hbad L R ε hε ?_
  intro u pick
  obtain ⟨ls,rs,r,hl,hr,he⟩ := h u pick
  exact (compare_products P t pick r ls rs hl hr _ _).trans he

end Extract
end Sec7
