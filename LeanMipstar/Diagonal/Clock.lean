import LeanMipstar.Diagonal.Serialize
import LeanMipstar.Machine.Poly.NatMul
import LeanMipstar.Diagonal.Prefix

/-!
# Polynomial clocks

Products and powers in unary, and reading four registers up to a clock.
-/

namespace MIPStar.Diagonal

open Machine Machine.Prog Function

private theorem unary_mul (n m : ℕ) :
    (List.replicate n ()).flatMap (fun _ => List.replicate m ()) =
      List.replicate (n * m) () := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, Nat.succ_mul,
      Nat.add_comm (n * m), List.replicate_add]

variable {α : Type} [DEnc α]

theorem mulTime {f g : α → ℕ} (hf : PolyTime fun a => List.replicate (f a) ())
    (hg : PolyTime fun a => List.replicate (g a) ()) :
    PolyTime fun a => List.replicate (f a * g a) () := by
  refine (hf.listFlatMap (hg.comp PolyTime.fst)).congr fun a => ?_
  exact congrArg toDat (unary_mul (f a) (g a))

theorem powTime {f : α → ℕ} (hf : PolyTime fun a => List.replicate (f a) ()) (c : ℕ) :
    PolyTime fun a => List.replicate (f a ^ c) () := by
  induction c with
  | zero => simp only [pow_zero]; exact PolyTime.const _
  | succ k ih => simp only [pow_succ]; exact mulTime ih hf

/-- The bounded input conversion in `\label{fig:halt_f}`, including clock generation
and all four reads. All scratch registers are freed for reuse by the two simulations. -/
theorem prepare_input {clock : α → List Unit} (hc : PolyTime clock) :
    ∃ (p : Prog) (b : ℕ), ∀ (a : α) (σ : Store), σ 0 = [] →
      σ 5 = (toDat a).ser → (∀ i ≥ 6, σ i = []) →
      ∃ τ, Runs p σ τ (b * (dsize a + 1) ^ b) ∧ τ 0 = [] ∧
        τ 5 = (toDat (clipped (dsize (clock a)) σ a)).ser ∧ ∀ i ≥ 6, τ i = [] := by
  obtain ⟨p, d, h⟩ := hc.shift
  have hcost : PolyBound fun a : α =>
      13 * dsize a + 2 + (d * (dsize a + 1) ^ d + (127 * dsize (clock a) + 25)) :=
    (((PolyBound.const 13).mul PolyBound.dsize).add (PolyBound.const 2)).add
      (((PolyBound.const d).mul ((PolyBound.dsize.add (PolyBound.const 1)).pow d)).add
      (((PolyBound.const 127).mul hc.sizeBound).add (PolyBound.const 25)))
  obtain ⟨b, hb⟩ := hcost
  refine ⟨copy 5 8 6 ;; p.rename (· + 8) ;; readFour, b, ?_⟩
  intro a σ h0 h5 hs
  have e := runs_copy (r := 5) (s := 8) (t := 6) (by decide) σ (hs 6 le_rfl)
  rw [hs 8 (by decide), List.append_nil, h5, length_ser_toDat] at e
  have f := h 8 a (update σ 8 (toDat a).ser) (update_self ..) (by
    intro i _ hi
    rw [update_of_ne (by omega)]
    exact hs _ (by omega))
  rw [update_idem] at f
  obtain ⟨τ, g, g0, g5, gs⟩ := runs_readFour a (update σ 8 (toDat (clock a)).ser)
    (by simp [h0]) (by simp [h5]) (fun i hi hne => by rw [update_of_ne hne]; exact hs i hi)
  rw [update_self, length_ser_toDat] at g g5
  refine ⟨τ, (e.seq (f.seq g)).mono (hb a), g0, ?_, gs⟩
  simpa only [clipped, update_of_ne (show 1 ≠ (8 : ℕ) by decide),
    update_of_ne (show 2 ≠ (8 : ℕ) by decide), update_of_ne (show 3 ≠ (8 : ℕ) by decide),
    update_of_ne (show 4 ≠ (8 : ℕ) by decide)] using g5

end MIPStar.Diagonal
