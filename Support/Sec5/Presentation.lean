import Mathlib.Data.Fintype.Basic

/-! The clock algebra uses monomial relations only. None denotes algebra zero,
and some [] denotes the unit. Paths are evaluated from right to left. -/
namespace Sec5
variable {S Λ Q : Type}

def eval (T : S → Q → Q) (w : List S) (x : Q) := w.foldr T x
def rhs (T : S → Q → Q) (o : Q) (w : Option (List S)) (x : Q) :=
  match w with
  | none => o
  | some v => eval T v x

structure Satisfies (T : S → Q → Q) (o : Q)
    (rel : Λ → List S × Option (List S)) : Prop where
  fixed : ∀ s, T s o = o
  law : ∀ l x, eval T (rel l).1 x = rhs T o (rel l).2 x

def Detected (rel : Λ → List S × Option (List S)) (w : List S) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (T : S → Q → Q) (o : Q),
    Satisfies T o rel ∧ ∃ x, eval T w x ≠ o

end Sec5
