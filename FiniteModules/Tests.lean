import FiniteModules.Parameters
import Support.StabMatrices
import Support.QuotConstants

/-! Finite signed-word tests with concrete suffix instances. A layout contains
only the finite presentation words, normalization recipes and a spelling
algorithm. Unitarity, tests and spectral identities are separate propositions. -/
noncomputable section
namespace FiniteModules
open Sec4.Characters Sec5.Tables Sec7 Sec7.TestBridge Sec7.BinTransport
open Improve.Bit.Canonical
open Published (Mat)

variable {S H N : Type} {m : ℕ}

abbrev Pos (w : List S) := {v : List S // v <:+ w}
abbrev Occ (w : List S) (d : Row m S) := {v : Pos w // d.1 :: v.val <:+ w}

instance posFintype (w : List S) : Fintype (Pos w) := by
  classical
  exact Fintype.ofFinset w.tails.toFinset (fun v => by rw [List.mem_toFinset, List.mem_tails]; rfl)

instance occFintype (w : List S) (d : Row m S) : Fintype (Occ w d) := by
  classical
  exact Fintype.ofFinite _

def indexOf (w v : List S) : Pos w := by
  classical
  exact if h : v <:+ w then ⟨v,h⟩ else ⟨w,List.suffix_refl _⟩

lemma indexOf_eq (w v : List S) (h : v <:+ w) : indexOf w v = ⟨v,h⟩ := by
  simp [indexOf,h]

abbrev Symbols (m : ℕ) (S : Type) := Letter m S ⊕ Letter m S
abbrev Kind (a : Index m) (S : Type) := Tuple.Index (V m) (Pair m) (Base S a.base) (Row m S)

def table (a : Index m) (w : List S) :
    Tuple.Data (V m) (Pair m) (Base S a.base) (Row m S) (Pos w) (Symbols m S) (Occ w) where
  first := (test S a).first
  constant := (test S a).constant
  action := (test S a).action
  stab := (test S a).stab
  root := (test S a).root
  row := (test S a).row
  col := (test S a).col
  before _ k := k.val
  after d k := ⟨d.1 :: k.val.val, k.property⟩

lemma adjacent (a : Index m) (w : List S) (s : S) (v : List S) (h : s :: v <:+ w)
    (i : Fin m) :
    Counting.usesPair (table a w) (indexOf w v) (indexOf w (s::v)) (input s i) := by
  have hv := (List.suffix_cons s v).trans h
  rw [indexOf_eq w v hv, indexOf_eq _ _ h]
  exact ⟨⟨⟨v,hv⟩,h⟩, rfl, rfl⟩

structure Layout (m : ℕ) (S H : Type) where
  a : Index m
  hCount : ℕ
  lCount : ℕ
  aux : Fin hCount → List (H ⊕ H)
  ambient : Fin lCount → List (Symbols m S)
  conjugate : Symbols m S → H ⊕ H → List (H ⊕ H)
  spell : List S → V m → List (H ⊕ H)

namespace Layout

variable (D : Layout m S H)

def sign (w : List S) (j : Pos w × V m) : List (H ⊕ H) :=
  if j.2 = 0 then [] else D.spell j.1.val j.2

def Fits (w : List S) (k : ℕ) : Prop :=
  Fintype.card (Pos w × V m) ≤ k ∧ (∀ j, (D.sign w j).length ≤ k) ∧
    ∀ j : Kind D.a S, Fintype.card (Tuple.Instances (Pos w) (Occ w) j) ≤ k

def depth [Fintype S] [Fintype H] :=
  Finset.univ.sup (fun p : Symbols m S × (H ⊕ H) => (D.conjugate p.1 p.2).length)

lemma depth_le [Fintype S] [Fintype H] (s : Symbols m S) (i : H ⊕ H) :
    (D.conjugate s i).length ≤ D.depth :=
  Finset.le_sup (f := fun p : Symbols m S × (H ⊕ H) => (D.conjugate p.1 p.2).length)
    (Finset.mem_univ (s,i))

end Layout

structure Trial (m : ℕ) (S H N : Type) [Fintype N] [DecidableEq N] where
  W : FreeGroup H →* Mat N
  u : Letter m S → Mat N
  J : Mat N

namespace Trial
variable [Fintype N] [DecidableEq N] (A : Trial m S H N) (D : Layout m S H)

def U (j : H ⊕ H) := A.W (Decompose.signed H j)
def Z (w : List S) (j : Pos w × V m) := word A.U (D.sign w j)

lemma zero (w : List S) (v : Pos w) : A.Z D w (v,0) = 1 := by
  simp [Z,Layout.sign]

def Unitary : Prop := (∀ g, Un (A.W g)) ∧ (∀ s, Un (A.u s)) ∧ Un A.J

local notation "Q" => Tr.Q (matrixTrace N)

/-- Use a common error envelope. H relators require norm control, all remaining
inequalities use squared norm. The commutator cost sums over both signs. -/
def Pass [Fintype H] (w : List S) (e : ℝ) : Prop :=
  A.Unitary ∧
  (∀ l, Q (A.W (Cells.raw (D.aux l)) - 1) ≤ e ^ 2) ∧
  (∀ s i, let g := letters A.u s
    Q (star g * A.U i * g - word A.U (D.conjugate s i)) ≤ e) ∧
  (∀ l, Q (word (letters A.u) (D.ambient l) - 1) ≤ e) ∧
  (∀ j, cost (matrixTrace N) A.U (A.Z D w j) ≤ e ∧ Q (A.Z D w j * A.Z D w j - 1) ≤ e) ∧
  (∀ j x, Q (matrix (A.Z D w) (letters A.u) (Tuple.lhs (table D.a w) j) x -
    matrix (A.Z D w) (letters A.u) (Tuple.rhs (table D.a w) j) x) ≤ e) ∧
  (let z := A.Z D w (indexOf w w, (table D.a w).first)
   Q (A.J * z * star A.J + z) ≤ e)

end Trial

/-- A finite identity in the specified quotient, *including* the scale of lazyD. -/
def Identity {G I : Type} [Fintype I] (R : Set (FreeGroup G)) (g : I → FreeGroup G)
    (k : ℝ) : Prop :=
  ∃ (r : ℕ) (z : Fin r → MonoidAlgebra ℝ (PresentedGroup R)),
    Certificate.SOS R (Certificate.lazyD g) k z

open Sec5.Linearize Improve.Bit Parameters
variable {O : Type} (eqs : O → List S × Option (List S)) (D : Layout m S H)

def NamedRoots : Prop :=
  ∃ L : Improve.Bit.System m (Presented eqs) (GroupOf D.ambient), Named L ∧ Nonempty (Constants L)

def Ambient [Fintype S] : Prop :=
  Identity (Prepared.presentation D.ambient) (Decompose.signed (Letter m S))
    (μ (Fintype.card S) m)

def Parabolic [Fintype S] : Prop :=
  Identity (Prepared.presentation D.ambient) (Stabilizer.subgen (test S D.a))
    (ν (Fintype.card S) m)

def Auxiliary [Fintype S] [Fintype H] : Prop :=
  Identity (Prepared.presentation D.aux) (Decompose.signed H)
    (1 / (4 * (axes (Fintype.card S) m : ℝ)))

end FiniteModules
