import Support.VanishSites

/-! Reading a fixed word in quotient representatives commutes with evaluation,
so equality in the quotient gives normalized errors tending to zero. -/
noncomputable section
namespace Vanish
open Filter Gadget MIPStar.Connes.AltPort
variable {ι L E : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}

lemma s_star (x : controlled f d) : star (send x) = send (adj f d x) := rfl

namespace Words
variable (f : Vanish.Gauge ι) (d : ι → ℕ) (U : L → ∀ i, UnitaryMatrix (d i))

def mat (i : ι) (l : L) := (U l i).val
def term : Term L → controlled f d
  | .id => 1
  | .label l => lift f d (U l)
  | .inv l => adj f d (lift f d (U l))

def block : List (Term L) → controlled f d
  | [] => 1
  | t::w => term f d U t * block w

theorem read (w : List (Term L)) (i : ι) :
    (block f d U w).val i = Word.eval 1 (mat d U i) w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change (term f d U t).val i * (block f d U w).val i = _
    rw [ih]
    cases t <;> rfl

theorem image (w : List (Term L)) : send (block f d U w) =
    Word.eval 1 (fun l => sign f d (U l)) w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [block,Context.s_mul,ih]
    cases t <;> rfl

def error (q : E → Word.Equality L) (e : E) (i : ι) :=
  Word.eval 1 (mat d U i) (q e).lhs -
    twist (q e).neg (Word.eval 1 (mat d U i) (q e).rhs)

theorem law (q : E → Word.Equality L)
    (h : Word.Equality.Valid q 1 (fun l => sign f d (U l))) (e : E) :
    Small f d (error d U q e) := by
  let x := block f d U (q e).lhs
  let y := block f d U (q e).rhs
  have a : send x = send (twist (q e).neg y) := by
    have b : send (twist (q e).neg y) = twist (q e).neg (send y) := by
      cases (q e).neg <;> rfl
    rw [b]
    unfold x y
    rw [image,image,h e]
  have k : x.val - (twist (q e).neg y).val = error d U q e := by
    funext i
    have b : (twist (q e).neg y).val i = twist (q e).neg (y.val i) := by
      cases (q e).neg <;> rfl
    simp only [Pi.sub_apply,b,x,y,read,error]
  rw [← k]
  exact (eq _ _).mp a

end Words
end Vanish
