import Support.Sec5.Tables

/-! Pass from the Section 7 conclusion on one expanding piece to finite
tables of bounded diameter, with no loss depending on the word length. -/
noncomputable section
namespace Sec5.Selected
open Filter Topology Finset Sec7 Sec7.Counting Sec7.TestBridge Sec7.BinTransport Tables

structure Sample (G : Type) where
  α : Type
  [fin : Fintype α]
  [dec : DecidableEq α]
  P : Finset α
  τ : G → Equiv.Perm α
  ne : P.Nonempty
  keeps : Preserves P τ

attribute [instance] Sample.fin Sample.dec

variable {S G C B D X : Type} {Y : D → Type} {m : ℕ} {Λ : Type*}
    [Fintype G] [Fintype C] [Fintype B]
abbrev Family (m : ℕ) (q : Sample G) := Table (Vec m) q.P
def dummy (G : Type) : Sample G where
  α := Unit
  P := univ
  τ _ := Equiv.refl _
  ne := univ_nonempty
  keeps := fun _ _ => Iff.rfl

def expands (q : Sample G) (h ξ : ℝ) : Prop :=
  ∀ Z ⊆ q.P, (h / 2) * (min Z.card (q.P \ Z).card : ℕ) / q.P.card - ξ ≤
    (∑ s, Complete.displacement (q.τ s) Z) / q.P.card

def moved (q : Sample G) (rel : Λ → List (G ⊕ G)) (l : Λ) :=
  failure q.P (relOK (permutations q.τ) rel l)

variable (R : Rules (Vec m) C B D (G ⊕ G))
    (d : S → Fin m → D)

def cost (q : Sample G) : Family m q → ℝ := defect R (permutations q.τ)
def op (q : Sample G) (s : S) : Family m q → Family m q :=
  step (permutations q.τ) R (d s)

omit [Fintype G] in
theorem cost_lip (q : Sample G) (x y : Family m q) :
    dist (cost R q x) (cost R q y) ≤ ((3:ℕ):ℝ) * dist x y := by
  rw [Real.dist_eq, abs_le]
  have hx := defect_lipschitz R _ (preserves_signed q.keeps) x y
  have hy := defect_lipschitz R _ (preserves_signed q.keeps) y x
  rw [dist_comm y x] at hy
  unfold cost
  norm_num
  constructor <;> linarith

def noise (m : ℕ) (δ : ℝ) := |δ| + 2 * (m : ℝ) * |δ|

theorem select (F : Tuple.Data (Vec m) C B D X (G ⊕ G) Y)
    (word : List S) (idx : List S → X)
    (rel : Λ → List (G ⊕ G)) (h ξ η δ : ℝ)
    (hr : rules F = R)
    (hbasis : ∀ s i j, F.row (d s i) j = if i = j then 1 else 0)
    (pair : ∀ s w, s :: w <:+ word → ∀ i, usesPair F (idx w) (idx (s :: w)) (d s i)) :
    ∃ (q : Sample G) (x : List S → Family m q),
      Outcome.Piece F (idx word) rel h ξ η δ →
      expands q h ξ ∧ (∀ l, moved q rel l ≤ η) ∧
      Chain (cost R q) (op R d q) (noise m δ) x word ∧ 1/8 ≤ dist (x word) 0 := by
  classical
  by_cases hp : Outcome.Piece F (idx word) rel h ξ η δ
  · obtain ⟨α,fin,dec,P,τ,bits,hne,keeps,ex,sig,mv,pred⟩ := hp
    let q : Sample G := ⟨α,P,τ,hne,keeps⟩
    let x := fun w => (⟨bits (idx w)⟩ : Table (Vec m) P)
    refine ⟨q,x,fun _ => ⟨ex,mv,?_,sig.trans (Tables.signal (x word) F.first)⟩⟩
    have hn := (defect_nn _ _ _).trans (low_defect _ F _ pred (idx word))
    unfold cost op noise
    rw [← hr, abs_of_nonneg hn]
    exact Tables.chain _ F bits hn pred word idx d hbasis pair
  · exact ⟨dummy G,fun _ => 0,fun h => (hp h).elim⟩

end Sec5.Selected
