import LeanMipstar.Machine.Poly.Flat
import LeanMipstar.Machine.Computable

import LeanMipstar.Machine.Timeout.Arith
import LeanMipstar.Machine.Basic

/-!
# Quoting raw words for the self-referential verifier

For `\label{fig:halt_f}` in arXiv:2001.04383v4, the machine which writes the description of
its own specialization must itself run in polynomial time. We use the project's prefix-free
tree encoding both inside this machine and at the boundary with raw verifier registers.
-/

namespace MIPStar.Diagonal

open Machine Machine.Prog Function

/-- The code for a Boolean and the preceding list constructor in the quotation step
of `\label{fig:halt_f}`. -/
def token (b : Bool) := true :: (toDat b).ser

theorem ser_word (w : List Bool) : (toDat w).ser = w.flatMap token ++ [false] := by
  induction w with
  | nil => rfl
  | cons b l ih => simp only [toDat_listCons, Dat.ser_cons, ih, List.flatMap_cons,
      token, List.cons_append, List.append_assoc]

private theorem quoteLoop {r d : ℕ} (h : r ≠ d) : ∀ (l : List Bool) (σ : Store),
    forBitsFun r (fun τ => update τ d (token false ++ τ d))
      (fun τ => update τ d (token true ++ τ d)) l σ =
    update (update σ r []) d (l.reverse.flatMap token ++ σ d)
  | [], σ => by simp [forBitsFun, h]
  | b :: l, σ => by
    rw [forBitsFun, quoteLoop h l, List.reverse_cons, List.flatMap_append]
    cases b <;> prog_ext

/-- Write a word received in reverse order into a serialized list, consuming the source.
The old destination is the suffix of the new one (the rest of the tuple in
`\label{fig:halt_f}`). -/
def serializeRev (r d : ℕ) : Prog :=
  push d false ;; forBits r (pushConst d (token false)) (pushConst d (token true))

theorem runs_serializeRev {r d : ℕ} (h : r ≠ d) (σ : Store) :
    Runs (serializeRev r d) σ (update (update σ r []) d ((toDat (σ r).reverse).ser ++ σ d))
      (9 * (σ r).length + 2) := by
  have loop := runs_forBits (runs_pushConst d (token false)) (runs_pushConst d (token true))
    (x := r) (fun τ => update_of_ne h _ _) (fun τ => update_of_ne h _ _)
    (update σ d (false :: σ d))
  refine ((runs_push d false σ).seq loop).of_eq ?_ ?_
  · rw [quoteLoop h, ser_word]
    simp only [update_self, List.append_assoc, List.cons_append, List.nil_append]
    prog_ext
  · simp [token, h]; omega

/-- Polynomial-time quotation. This is the computational part of the self-description
operation in `\label{fig:halt_f}`, for any data type with a tree encoding. -/
theorem polyTime_serialize {α : Type*} [DEnc α] :
    PolyTime (fun x : α => (toDat x).ser) := by
  refine PolyTime.of_computes (p := moveRev 0 1 ;; serializeRev 1 0)
    (T := fun x => 15 * dsize x + 3) ?_
    (((PolyBound.const 15).mul PolyBound.dsize).add (PolyBound.const 3))
  intro x σ h0 hs
  have h1 := hs 1 (by decide) (by decide)
  refine ((runs_moveRev (r := 0) (s := 1) (by decide) σ).seq
    (runs_serializeRev (r := 1) (d := 0) (by decide) _)).of_eq ?_ ?_
  · prog_ext
  · simp [h0, h1, dsize]; omega

end MIPStar.Diagonal
