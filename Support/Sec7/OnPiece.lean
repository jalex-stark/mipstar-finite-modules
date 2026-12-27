import Support.Sec7.Grouping
import Support.Sec7.Complete

/-!
# One expanding piece satisfies the selected predicates

Conjugation and rounding may have different error scales. We preserve
the original partition throughout, and use the larger error for the finite
test estimates. The relator filter may exclude additional pieces.
-/
noncomputable section
namespace Sec7.OnPiece
open Finset TestBridge Counting
open BinTransport (letters permutations)

variable {α A L J G : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype L]

lemma raiseRounded {E : Resolution α A} {P : Resolution L A} {t : Tr A}
    {piece : α → L} {W : J → A} {x y : ℝ}
    (h : Rounded E P t piece W x) (hle : x ≤ y) :
    Rounded E P t piece W y :=
  ⟨h.unit, fun p => (h.near p).trans hle, fun p => (h.leak p).trans hle⟩

omit [Fintype L] in
lemma raiseCompleted {E : Resolution α A} {t : Tr A} {piece : α → L}
    {U : G → A} {π : G → Equiv.Perm α} {x y : ℝ}
    (h : Completed E t piece U π x) (hle : x ≤ y) :
    Completed E t piece U π y :=
  ⟨h.unit, h.inside, fun g b => (h.move g b).trans hle⟩

variable {V C B D X S : Type} {Y : D → Type} {Λ : Type*}
  [Fintype Λ] [Fintype S] [DecidableEq L] [DecidableEq α]
  [Fintype X] [Fintype V] [Fintype C] [Fintype B] [Fintype D]
  [∀ d, Fintype (Y d)] [Add V] [Zero V]

/-- All conclusions pertain to the same nonempty fiber. Its expansion
uses the forward generator list. The tests and relators use signed letters. -/
theorem select (F : Tuple.Data V C B D X (S ⊕ S) Y)
    (E : Resolution α A) (t : Tr A) (piece : α → L)
    (W : X × V → A) (u : S → A) (τ : S → Equiv.Perm α) (r₁ r₂ : ℝ)
    (hw : Rounded E (Grouping.pieces E piece) t piece W r₂)
    (hc : Completed E t piece (letters u) (permutations τ) r₁)
    (hr₁ : 0 ≤ r₁) (hr₂ : max r₁ r₂ ≤ 1 / 256)
    (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (hzero : ∀ w, W (w,0) = 1)
    (full : X) (j : A) (hj : Un j)
    (hflip : t.Q (j * W (full,F.first) * star j + W (full,F.first)) ≤ 1 / 64)
    (R : ℝ) (hR : 0 < R)
    (ratio : ∀ a b, piece a = piece b → t.τ (E.p a) ≤ R * t.τ (E.p b))
    (bad : Finset L)
    (hbad : (∑ i ∈ bad, t.τ ((Grouping.pieces E piece).p i)) ≤ 1 / 16)
    (h ξ : ℝ)
    (expansion : ∀ i, i ∉ bad → (fiber piece i).Nonempty → ∀ Z ⊆ fiber piece i,
      (h / 2) * (min Z.card ((fiber piece i) \ Z).card : ℕ) / (fiber piece i).card - ξ ≤
        (∑ s, Complete.displacement (τ s) Z) / (fiber piece i).card)
    (rel : Λ → List (S ⊕ S)) :
    let r := max r₁ r₂
    let bits := fun w v a => !(table E t W (w,v) a)
    let δ := R * (2 * ∑ k, budget t W (letters u) r (Tuple.lhs F k) (Tuple.rhs F k))
    ∃ i, i ∉ bad ∧ (fiber piece i).Nonempty ∧
      (∀ Z ⊆ fiber piece i,
        (h / 2) * (min Z.card ((fiber piece i) \ Z).card : ℕ) / (fiber piece i).card - ξ ≤
          (∑ s, Complete.displacement (τ s) Z) / (fiber piece i).card) ∧
      (1 / 4) / R ≤ failure (fiber piece i) (table E t W (full,F.first)) ∧
      (∀ l, failure (fiber piece i) (relOK (permutations τ) rel l) ≤
        R * (16 * ∑ k, relBudget t (letters u) r rel k)) ∧
      Predicates F (permutations τ) bits (fiber piece i) δ := by
  intro r bits δ
  obtain ⟨i,hi,hne,hs,hrel,hpred,_⟩ := extract_counting F (permutations τ) E
    (Grouping.pieces E piece) t piece W (letters u) r
    (raiseRounded hw (le_max_right _ _)) (raiseCompleted hc (le_max_left _ _))
    (hr₁.trans (le_max_left _ _)) hr₂ hstar hone (Grouping.inclusion E piece)
    hzero full j hj hflip R hR ratio bad hbad rel
  exact ⟨i,hi,hne,expansion i hi hne,hs,hrel,hpred⟩


end Sec7.OnPiece
