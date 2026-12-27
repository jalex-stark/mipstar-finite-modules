import LeanMipstar.Language.Law

/-!
# A polynomial clock in unary
-/

namespace MIPStar.Language

open Machine Diagonal

/-- A clock polynomial in the raw input length, in unary. -/
def timer (k : ℕ) (z : Word) := List.replicate (k * (z.length + 1) ^ k) ()

theorem polyTime_timer (k : ℕ) : PolyTime (timer k) := by
  have h : PolyTime fun w : Word => List.replicate (w.length + 1) () :=
    (PolyTime.const ()).listCons PolyTime.id.listLength
  exact mulTime (f := fun _ => k) (PolyTime.const _) (powTime h k)

end MIPStar.Language
