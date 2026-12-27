import Support.WireBoard
import Support.ChainLoss
import Mathlib.Tactic.DeriveFintype

/-! Reduce every equation to a template with three ports. Missing
operands use a dummy label. Repeated names refer to the same ports. -/
noncomputable section
namespace Wire
open Gadget MIPStar.Connes.AltPort
inductive Kind where
  | unit | direct | inverse
  deriving Fintype

abbrev Shape := Bool × Kind × Kind × Kind
abbrev Pos := Fin 3
def atom (i : Pos) : Kind → Term Pos
  | .unit => .id
  | .direct => .label i
  | .inverse => .inv i

def template (s : Shape) : Equation Pos :=
  ⟨s.1,atom 0 s.2.1,atom 1 s.2.2.1,atom 2 s.2.2.2⟩

variable {L R : Type}
def kind : Term L → Kind
  | .id => .unit
  | .label _ => .direct
  | .inv _ => .inverse

def name : Term L → Option L
  | .id => none
  | .label l | .inv l => some l

variable (q : Equation L)
def shape : Shape := (q.neg,kind q.x,kind q.y,kind q.z)
def plug : Pos → Option L := ![name q.x,name q.y,name q.z]
def route (j : Port Pos) : Port (Option L) :=
  Sum.map id (Sum.map id (Prod.map (plug q) id)) j

lemma eval_atom [Ring R] [StarRing R] (u : Option L → R) (i : Pos)
    (t : Term L) (h : plug q i = name t) :
    (atom i (kind t)).eval 1 (u ∘ plug q) = t.eval 1 (fun l => u (some l)) := by
  cases t <;> simp [atom,kind,Term.eval,h,name]

lemma reduce [Ring R] [StarRing R] (u : Option L → R) :
    let e := template (shape q)
    e.x.eval 1 (u ∘ plug q) * e.y.eval 1 (u ∘ plug q) -
      twist e.neg (e.z.eval 1 (u ∘ plug q)) =
    q.x.eval 1 (u ∘ some) * q.y.eval 1 (u ∘ some) - twist q.neg (q.z.eval 1 (u ∘ some)) := by
  dsimp only [template,shape]
  rw [eval_atom q u 0 q.x rfl,eval_atom q u 1 q.y rfl,eval_atom q u 2 q.z rfl]
  rfl

lemma loss_plug {d : ℕ} (u : Option L → UnitaryMatrix d) :
    Chain.loss (template (shape q)) (u ∘ plug q) = Chain.loss q (u ∘ some) := by
  exact congrArg (Sec7.matrixTrace (Fin d)).Q (reduce q (fun l => (u l).val))

end Wire
