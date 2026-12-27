import Support.QuotCanonical
import Support.YesReadBlock

/-! The cycle chart only uses the inclusion of the first m coordinates. -/
namespace Axial
abbrev N (m : ℕ) := Fin m ⊕ Fin 4

structure Frame (m : ℕ) where
  e : Fin m ↪ N m

def frame (m : ℕ) : Frame m where
  e := Function.Embedding.inl
end Axial
