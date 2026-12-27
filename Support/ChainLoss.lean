import Support.GadgetWordEquality
import Support.PlayExtract

/-! Squared normalized trace cost of a signed binary equation. -/
noncomputable section
namespace Chain

open MIPStar.Connes.AltPort Gadget

def loss {L : Type} {d : ℕ} (q : Gadget.Equation L) (u : L → UnitaryMatrix d) :=
  (Sec7.matrixTrace (Fin d)).Q
    ((q.x.eval 1 (fun l => (u l).val)) * (q.y.eval 1 (fun l => (u l).val)) -
      Gadget.twist q.neg (q.z.eval 1 (fun l => (u l).val)))

variable {d : ℕ} {L : Type}

lemma isU_val (U : UnitaryMatrix d) : IsU U.val := ⟨U.prop.2, U.prop.1⟩

lemma isU_atom (u : L → UnitaryMatrix d) (a : Term L) :
    IsU (a.eval 1 (fun l => (u l).val)) := by
  cases a with
  | id => exact IsU.one
  | label l => exact isU_val (u l)
  | inv l => exact (isU_val (u l)).adj

lemma toUn {X : CMatrix d} (h : IsU X) : Sec7.Un X := ⟨h.left, h.right⟩

lemma unit_le {X : CMatrix d} (h : IsU X) : (Sec7.matrixTrace (Fin d)).Q X ≤ 1 := by
  rw [Sec7.Tr.Q, h.left]
  change (1 : CMatrix d).trace.re / (Fintype.card (Fin d) : ℝ) ≤ 1
  rw [Matrix.trace_one, Complex.natCast_re]
  exact div_self_le_one _

lemma twist_Q (n : Bool) (X : CMatrix d) :
    (Sec7.matrixTrace (Fin d)).Q (twist n X) = (Sec7.matrixTrace (Fin d)).Q X := by
  cases n <;> simp [twist]

theorem loss_nn (q : Equation L) (u : L → UnitaryMatrix d) : 0 ≤ loss q u :=
  (Sec7.matrixTrace (Fin d)).nn _

theorem loss_le (q : Equation L) (u : L → UnitaryMatrix d) : loss q u ≤ 4 := by
  unfold loss
  refine ((Sec7.matrixTrace (Fin d)).minus _ _).trans ?_
  rw [twist_Q]
  linarith only [unit_le ((isU_atom u q.x).mul (isU_atom u q.y)), unit_le (isU_atom u q.z)]

theorem loss_range (q : Equation L) (u : L → UnitaryMatrix d) :
    0 ≤ loss q u ∧ loss q u ≤ 4 := ⟨loss_nn q u, loss_le q u⟩

end Chain
