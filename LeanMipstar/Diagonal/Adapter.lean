import LeanMipstar.Diagonal.Clock

/-!
# From a polynomial-time test to a decision program

A flat program for any test that reads four strings up to a clock, with a time bound
independent of the four strings.
-/

namespace MIPStar.Diagonal

open Machine Machine.Prog Function

private def finish : Prog := case 5 skip skip (push 0 true)

private theorem run_finish (b : Bool) (σ : Store) (h0 : σ 0 = []) (h5 : σ 5 = (toDat b).ser) :
    ∃ τ, Runs finish σ τ 3 ∧ (τ 0 = [true] ↔ b = true) := by
  unfold finish
  cases b
  · exact ⟨_, (Runs.caseF (l := []) h5 (runs_skip σ)).mono (by decide), by simp [h0]⟩
  · exact ⟨_, Runs.caseT (l := [false, false]) h5 (runs_push 0 true σ), by simp [h0]⟩

section

variable {α : Type} [DEnc α]

private theorem dsize_clipped (l : ℕ) (σ : Store) (a : α) :
    dsize (clipped l σ a) ≤ dsize a + 16 * l + 8 := by
  have h (i : ℕ) : dsize ((σ i).take l) ≤ 4 * l + 1 := by
    refine (natPoly_dsize_bool_list_le _).trans ?_
    rw [List.length_take]; omega
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp only [clipped, dsize_pair]; omega

/-- Convert a polynomial-time test into the body of `\label{fig:halt_f}` on a prepared
payload. Scratch space may be reused because the prefix reader frees it. -/
theorem test_program {clock : α → List Unit} (hc : PolyTime clock)
    {J : Input α → Bool} (hJ : PolyTime J) :
    ∃ (p : Prog) (d : ℕ), ∀ (a : α) (σ : Store), σ 0 = [] →
      σ 5 = (toDat a).ser → (∀ i ≥ 6, σ i = []) →
      ∃ τ, Runs p σ τ (d * (dsize a + 1) ^ d) ∧
        (τ 0 = [true] ↔ J (clipped (dsize (clock a)) σ a) = true) := by
  obtain ⟨p, b, hp⟩ := prepare_input hc
  obtain ⟨q, k, hq⟩ := hJ.shift
  have hsize : PolyBound fun a => dsize a + 16 * dsize (clock a) + 8 + 1 :=
    ((PolyBound.dsize.add ((PolyBound.const 16).mul
      hc.sizeBound)).add (PolyBound.const 8)).add (PolyBound.const 1)
  have hcost : PolyBound fun a : α =>
      b * (dsize a + 1) ^ b + (k * (dsize a + 16 * dsize (clock a) + 8 + 1) ^ k + 3) :=
    (PolyBound.add (g := fun a => b * (dsize a + 1) ^ b) ⟨b, fun _ => le_rfl⟩
      (((PolyBound.const k).mul (hsize.pow k)).add (PolyBound.const 3)))
  obtain ⟨d, hd⟩ := hcost
  refine ⟨p ;; q.rename (· + 5) ;; finish, d, ?_⟩
  intro a σ h0 h5 hs
  obtain ⟨τ, hτ, g0, g5, gs⟩ := hp a σ h0 h5 hs
  have g := hq 5 (clipped (dsize (clock a)) σ a) τ g5 (fun r _ hr => gs _ (by omega))
  obtain ⟨υ, hυ, hout⟩ := run_finish (J (clipped (dsize (clock a)) σ a))
    (update τ 5 (toDat (J (clipped (dsize (clock a)) σ a))).ser) (by simp [g0]) (update_self ..)
  refine ⟨υ, (hτ.seq (g.seq hυ)).mono (le_trans ?_ (hd a)), hout⟩
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (dsize_clipped _ _ _) _) _)) _) _

end

end MIPStar.Diagonal
