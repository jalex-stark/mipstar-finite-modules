import LeanMipstar.Diagonal.Adapter
import LeanMipstar.Machine.Timeout.Arith
import LeanMipstar.Machine.Basic
import LeanMipstar.Tables.Inputs
import LeanMipstar.Tables.Output
import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Game.Basic
import LeanMipstar.Statement
import LeanMipstar.Machine.Univ.Turing
import LeanMipstar.Diagonal.Encoding
import LeanMipstar.Game.Schmidt
import LeanMipstar.Machine.Poly.ListNat

/-!
# Polynomial bounds in terms of the input length and in unary
-/

namespace MIPStar.Diagonal

open Machine

/-- A polynomial bound in tree size gives a polynomial bound in raw binary input length,
as used in `\label{def:mipstar}`. -/
theorem raw_bound {f : List Bool → ℕ} (hf : PolyBound f) :
    ∃ d, ∀ w, f w ≤ d * (w.length + 1) ^ d := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := poly_comp c 4
  refine ⟨d, fun w => (hc w).trans (hd _ _ ?_)⟩
  have h := natPoly_dsize_bool_list_le w
  have : w.length + 1 ≤ (w.length + 1) ^ 4 := Nat.le_self_pow (by decide) _
  omega

/-- Convert a polynomially bounded binary answer to unary for use as a clock in
`\label{thm:halting}`. -/
theorem unary_of_bound {α : Type} [DEnc α] {f : α → ℕ} (hf : PolyTime f) (h : PolyBound f) :
    PolyTime fun x => List.replicate (f x) () := by
  obtain ⟨c, hc⟩ := h
  have hs : PolyTime fun x : α => List.replicate (dsize x + 1) () := by
    refine ((PolyTime.const ()).listCons polyTime_serialize.listLength).congr fun x => ?_
    rw [length_ser_toDat, List.replicate_succ]
  have hu := mulTime (f := fun _ => c) (PolyTime.const _) (powTime hs c)
  refine (hf.natToUnaryCapped hu).congr fun x => ?_
  rw [List.length_replicate, min_eq_left (hc x)]

end MIPStar.Diagonal
