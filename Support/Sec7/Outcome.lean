import Support.Sec7.Prepared
import Support.Sec7.OnPiece

/-! The conclusion concerns a single invariant finite set with counting
measure. Its statement has no dependence on matrices or weighted bins. -/
noncomputable section
namespace Sec7.Outcome
open Finset TestBridge Counting Prepared
open BinTransport (letters permutations)
variable {V C B D X S : Type} {Y : D → Type} {Λ : Type*}
    [Add V] [Zero V] [Fintype S]

def Piece (F : Tuple.Data V C B D X (S ⊕ S) Y) (full : X) (rel : Λ → List (S ⊕ S))
    (h ξ η δ : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
    (P : Finset α) (τ : S → Equiv.Perm α) (bits : X → V → α → Bool),
    P.Nonempty ∧ (∀ s a, τ s a ∈ P ↔ a ∈ P) ∧
    (∀ Z ⊆ P, (h / 2) * (min Z.card (P \ Z).card : ℕ) / P.card - ξ ≤
          (∑ s, Complete.displacement (τ s) Z) / P.card) ∧
    1 / 8 ≤ failure P (fun a => !(bits full F.first a)) ∧
    (∀ l, failure P (relOK (permutations τ) rel l) ≤ η) ∧
    Predicates F (permutations τ) bits P δ

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty S] [Fintype Λ]
    [Fintype X] [Fintype V] [Fintype C] [Fintype B] [Fintype D] [∀ d, Fintype (Y d)]
    {A : Type*} [Ring A] [StarRing A]

def tupleError (F : Tuple.Data V C B D X (S ⊕ S) Y) (t : Tr A)
    (W : X × V → A) (u : S → A) (r : ℝ) :=
  2 * ∑ k, budget t W (letters u) r (Tuple.lhs F k) (Tuple.rhs F k)

def relError (rel : Λ → List (S ⊕ S)) (t : Tr A) (u : S → A) (r : ℝ) :=
  16 * ∑ l, relBudget t (letters u) r rel l

theorem extract (F : Tuple.Data V C B D X (S ⊕ S) Y) (E : Resolution α A) (t : Tr A)
    (W : X × V → A) (u : S → A) (rel : Λ → List (S ⊕ S)) (d b r h ξ r₂ : ℝ)
    (hw : ∀ (L : Type) [Fintype L] [DecidableEq L] (piece : α → L),
      Rounded E (Grouping.pieces E piece) t piece W r₂)
    (prep : Ready E t u d b r h ξ)
    (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (hzero : ∀ w, W (w,0) = 1) (full : X) (j : A) (hj : Un j)
    (hflip : t.Q (j * W (full,F.first) * star j + W (full,F.first)) ≤ 1 / 64)
    (hd : Real.exp d ≤ 2) (hb : Real.exp d * b / ξ ≤ 1 / 16)
    (hr : max (4 * (r + Real.exp d * b)) r₂ ≤ 1 / 256) :
    let a := max (4 * (r + Real.exp d * b)) r₂
    Piece F full rel h ξ (Real.exp d * relError rel t u a)
      (Real.exp d * tupleError F t W u a) := by
  intro a
  obtain ⟨L,inst,dec,piece,bad,τ,hc,ratio,hbad,hex⟩ := prep
  obtain ⟨s⟩ := ‹Nonempty S›
  have hn : 0 ≤ 4 * (r + Real.exp d * b) :=
    (t.nn _).trans (hc.move (.inl s) (fun _ => false))
  obtain ⟨i,_,hne,expand,signal,rels,pred⟩ :=
    OnPiece.select F E t piece W u τ _ r₂ (hw L piece) hc hn hr hstar hone hzero
      full j hj hflip _ (Real.exp_pos d) ratio bad (hbad.trans hb) h ξ hex rel
  refine ⟨α,inferInstance,inferInstance,fiber piece i,τ,fun w v a => !(table E t W (w,v) a),
    hne, ?_, expand, ?_, rels, pred⟩
  · intro g x
    have hi : piece (τ g x) = piece x := hc.inside (.inl g) x
    simp only [mem_fiber, hi]
  · simp only [Bool.not_not]
    exact le_trans ((le_div_iff₀ (Real.exp_pos d)).mpr (by linarith)) signal

end Sec7.Outcome
