import Support.QuotTests
import Support.QuotRing
import Support.QuotCoord

/-! Fixed presentation identities suffice to instantiate the roots on the
sequence quotient. No analytic estimates on fixed words are input. -/
noncomputable section
open Filter Sec5 Sec5.Selected Sec5.Tables Sec5.Linearize SteinbergAction Sec4.Characters
open Stabilizer
namespace Improve.Bit
variable {ι G C B D S O : Type} {Λ : Type*} {m : ℕ} {f : Filter ι} {q : ι → Sample G}
    {rel : Λ → List (G ⊕ G)} {R : Rules (V m) C B D (G ⊕ G)}
    {eqs : O → List S × Option (List S)} {d : S → Fin m → D}

/-- The three group identities before applying the representation. -/
structure System (m : ℕ) (E L : Type) [Ring E] [Group L] where
  rank : 4 ≤ m
  x : Fin m → Fin m → E → L
  root_add : ∀ {i j}, i ≠ j → ∀ (r s : E), x i j (r+s) = x i j r * x i j s
  disjoint : ∀ {i j k l}, i ≠ j → k ≠ l → i ≠ l → j ≠ k → ∀ (r s : E),
    x i j r * x k l s = x k l s * x i j r
  chain : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → ∀ (r s : E),
    x i j r * x j k s = x i k (r*s) * (x j k s * x i j r)

variable {L : System m (Presented eqs) (GroupOf rel)} {o : Orbit R rel}

/-- Matching the concrete tests with letters in the fixed group. -/
structure Shape (o : Orbit R rel) (d : S → Fin m → D)
    (L : System m (Presented eqs) (GroupOf rel)) : Prop where
  unit : ∀ i j, i ≠ j → ∃ c, gen rel (R.constant c) = L.x i j 1 ∧
    R.action c = RankTail.transv i j
  constants : ∀ c, ∃ i j, i ≠ j ∧ gen rel (R.constant c) = L.x i j 1 ∧
    R.action c = RankTail.transv i j
  letters : ∀ i j, i ≠ j → ∀ s, ∃ g, gen rel g = L.x i j (monomial eqs [s]) ∧
    column o.col g = j
  stabilizers : ∀ b, ∃ i r, i ≠ column o.col (R.stab b) ∧
    gen rel (R.stab b) = L.x i (column o.col (R.stab b)) r
  rows : ∀ s i, ∃ j, i ≠ j ∧ R.col (d s i) = coord j ∧
    gen rel (R.root (d s i)) = L.x i j (monomial eqs [s])

variable [Fintype Λ]

def roots (h : Holds f q rel) (L : System m (Presented eqs) (GroupOf rel)) :
    Roots m (Presented eqs) (Space f q) where
  rank := L.rank
  x i j r := move f rel (L.x i j r)
  root_add hij r s u := by rw [L.root_add hij, h.mul]
  disjoint hij hkl hil hjk r s u := by rw [← h.mul, L.disjoint hij hkl hil hjk, h.mul]
  chain hij hjk hik r s u := by rw [← h.mul, L.chain hij hjk hik, h.mul,h.mul]
