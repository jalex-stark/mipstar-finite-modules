import Mathlib
import LeanMipstar.Statement
import LeanMipstar.Semidecide.Complete
import LeanMipstar.Semidecide.Computable

/-!
# MIP\* ⊆ RE

`a / (b + 1) < ω*(C)` holds iff some witness passes the primitive-recursive `check`
(`gt_iff_exists_witness`), so the predicate is the domain of an unbounded search.
-/

namespace MIPStar

/-- **MIP\* ⊆ RE**: the entangled value of a finite game is lower semicomputable. A search over
witnesses `w`, run by `Nat.rfind`, halts exactly when `check C a b w = true` for some `w`. -/
theorem qValueLowerSemicomputable : QValueLowerSemicomputable := by
  obtain ⟨F, hF, hFp⟩ : ∃ F : (CGame × ℕ × ℕ) × List ℕ → Bool,
      (∀ q, F q = Semidecide.check q.1.1 q.1.2.1 q.1.2.2 q.2) ∧ Primrec F :=
    ⟨_, fun _ => rfl, Semidecide.PR.check_primrec⟩
  have hc : Primrec fun q : (CGame × ℕ × ℕ) × ℕ =>
      Semidecide.check q.1.1 q.1.2.1 q.1.2.2 (Denumerable.ofNat (List ℕ) q.2) :=
    (hFp.comp (Primrec.fst.pair ((Primrec.ofNat (List ℕ)).comp Primrec.snd))).of_eq
      fun q => hF _
  have hp2 : Partrec₂ fun (a : CGame × ℕ × ℕ) (n : ℕ) =>
      (Part.some (Semidecide.check a.1 a.2.1 a.2.2 (Denumerable.ofNat (List ℕ) n)) : Part Bool) :=
    hc.to_comp.partrec
  have hp := Partrec.rfind hp2
  unfold QValueLowerSemicomputable
  refine REPred.of_eq hp.dom_re fun p => ?_
  rw [Semidecide.gt_iff_exists_witness]
  simp only [Nat.rfind_dom, Part.mem_some_iff, Part.some_dom, implies_true, and_true]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, hn.symm⟩
  · rintro ⟨w, hw⟩
    exact ⟨Encodable.encode w, by simp [hw]⟩

end MIPStar
