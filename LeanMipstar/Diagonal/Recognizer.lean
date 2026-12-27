import LeanMipstar.Diagonal.Exponent

/-!
# Binary recognizers for recursively enumerable languages

A final one bit preserves the length of words ending in zeros, including the empty word.
-/

namespace MIPStar.Diagonal

open Machine Machine.Prog Machine.Univ Function

private def marked (w : List Bool) := bitsVal (w ++ [true])

private def unmark (n : ℕ) := n.bits.reverse.tail.reverse

private theorem marked_bits (w : List Bool) : (marked w).bits = w ++ [true] := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change (Nat.bit b (marked w)).bits = b :: (w ++ [true])
    rw [← natPoly_bits_bit, ih]
    cases w <;> rfl

private theorem unmark_marked (w : List Bool) : unmark (marked w) = w := by
  simp [unmark, marked_bits]

private theorem primrec_unmark : Primrec unmark :=
  Primrec.list_reverse.comp
    (Primrec.list_tail.comp (Primrec.list_reverse.comp Tables.primrec_bits))

private def transport : Prog :=
  moveRev 0 1 ;; push 1 true ;; Timeout.bitsToU 1 0 2 3

private theorem transport_spec (w : List Bool) :
    Ex transport (init [w]).st (init [unary (marked w)]).st := by
  let σ := (init [w]).st
  have e0 : σ 0 = w := rfl
  have e1 : σ 1 = [] := rfl
  have e2 : σ 2 = [] := rfl
  have e3 : σ 3 = [] := rfl
  have a := runs_moveRev (r := 0) (s := 1) (by decide) σ
  have d := Timeout.runs_bitsToU (src := 1) (d := 0) (T := 2) (U := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (marked w).bits.reverse 0 (update (update σ 0 []) 1 (true :: w.reverse))
    (by simp [marked_bits]) (by simp) (by simp [e2]) (by simp [e3])
  rw [Timeout.foldl_msb_bits] at d
  have e : Ex (push 1 true) (update (update σ 0 []) 1 (w.reverse ++ []))
      (update (update σ 0 []) 1 (true :: w.reverse)) := by
    simpa using ex_of_runs (runs_push 1 true (update (update σ 0 []) 1 w.reverse))
  rw [e0, e1] at a
  have final := (ex_of_runs a).seq (e.seq (ex_of_runs d))
  convert final using 1
  funext i
  cases i with
  | zero => simp [init, unary]
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => rfl

/-- Every recursively enumerable language of bit strings admits a single flat recognizer.
This is the only computability input to the hard inclusion of `\label{cor:mip-re}`. -/
theorem recognizer {L : List Bool → Prop} (hL : REPred L) :
    ∃ U : Flat, ∀ w, L w ↔ ∃ t, HaltsWithin U (init [w]) t := by
  let f : ℕ →. ℕ := fun n => (Part.assert (L (unmark n)) fun _ => Part.some ()).map fun _ => 0
  have hf : Partrec f :=
    Partrec.map (hL.comp primrec_unmark.to_comp) (Computable.const 0).to₂
  obtain ⟨p, hp⟩ := Prog.exists_of_partrec (Partrec.nat_iff.mp hf)
  refine ⟨compile (transport ;; p), ?_⟩
  intro w
  let σ := (init [unary (marked w)]).st
  have hw : L w ↔ (f (marked w)).Dom := by
    simp only [f, Part.map_Dom, Part.assert, unmark_marked]
    exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩
  have hσ := hp (marked w) σ rfl (by
    intro r _ hr
    cases r with
    | zero => contradiction
    | succ r => rfl)
  refine hw.trans (Iff.trans ?_ (exists_exec_iff_halts (transport ;; p) (init [w]).st))
  constructor
  · intro hd
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
    exact ⟨_, (transport_spec w).seq (hσ.1 y hy)⟩
  · rintro ⟨τ, he⟩
    obtain ⟨σ', h₁, h₂⟩ := Ex.of_seq he
    rw [h₁.det (transport_spec w)] at h₂
    exact hσ.2 ⟨τ, h₂⟩

end MIPStar.Diagonal
