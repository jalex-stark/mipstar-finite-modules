import Support.GadgetWordEquality

/-! Spread a solution in the distinguished corner over the four
translated projections. This gives a unital solution on the original
space without cutting, taking traces, or choosing any matrix basis. -/
namespace Gadget
open Finset Word
variable {R : Type*} [Ring R] [StarRing R] {L E : Type*}

namespace Frame
variable (f : Frame R) {x y : R}

def copyAt (i : Site) (x : R) := f.X i * x * f.X i

def spread (x : R) := ∑ i, f.copyAt i x

lemma copy_unit (i : Site) : f.copyAt i (f.p 0) = f.p i := by
  rw [copyAt,f.shift,add_zero,mul_assoc,(f.sign i).sq,mul_one]

lemma copy_mul (i : Site) (x y : R) :
    f.copyAt i x * f.copyAt i y = f.copyAt i (x*y) := by
  simp only [copyAt,← mul_assoc]
  rw [mul_assoc _ (f.X i) (f.X i),(f.sign _).sq,mul_one]

lemma copy_orth {i j : Site} (ij : i ≠ j) (hx : Corner (f.p 0) x) (hy : Corner (f.p 0) y) :
    f.copyAt i x * f.copyAt j y = 0 := by
  have er : f.copyAt i x * f.p i = f.copyAt i x := by
    rw [← f.copy_unit i,f.copy_mul,hx.right]
  have el : f.p j * f.copyAt j y = f.copyAt j y := by
    rw [← f.copy_unit j,f.copy_mul,hy.left]
  rw [← er,← el,← mul_assoc,mul_assoc _ (f.p i) (f.p j),f.orth i j ij,mul_zero,zero_mul]

lemma spread_mul (hx : Corner (f.p 0) x) (hy : Corner (f.p 0) y) :
    f.spread x * f.spread y = f.spread (x*y) := by
  unfold spread
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,sum_eq_single i,f.copy_mul]
  · exact fun j _ h => f.copy_orth (Ne.symm h) hx hy
  · simp

lemma spread_star (x : R) : star (f.spread x) = f.spread (star x) := by
  simp only [spread,star_sum,copyAt,star_mul,(f.sign _).sa,mul_assoc]

lemma spread_twist (n : Bool) (x : R) :
    f.spread (twist n x) = twist n (f.spread x) := by
  cases n <;> simp [spread,copyAt,twist]

variable (mass : ∑ i, f.p i = 1)
include mass

lemma spread_one : f.spread (f.p 0) = 1 := by
  simp only [spread,f.copy_unit,mass]

theorem spread_unitary (hx : Corner (f.p 0) x) : IsU (f.spread x) := by
  constructor
  · rw [f.spread_star,f.spread_mul hx (hx.adj (f.sa 0)),hx.first,f.spread_one mass]
  · rw [f.spread_star,f.spread_mul (hx.adj (f.sa 0)) hx,hx.second,f.spread_one mass]

theorem spread_eval {u : L → R} (h : InCorner (f.p 0) u) (w : List (Term L)) :
    eval 1 (f.spread ∘ u) w = f.spread (eval (f.p 0) u w) := by
  induction w with
  | nil => exact (f.spread_one mass).symm
  | cons a w ih =>
    have ha : a.eval 1 (f.spread ∘ u) = f.spread (a.eval (f.p 0) u) := by
      cases a with
      | id => exact (f.spread_one mass).symm
      | label _ => rfl
      | inv l => exact f.spread_star (u l)
    rw [eval,eval,ha,ih,f.spread_mul (h.atom _) (h.closed _)]

end Frame

namespace Word.Equality
variable (q : E → Equality L)

theorem spread {c : Coordinates R} {X : Site → R} {U : Label (toWord q) → Site → Site → R}
    (torsion : ∀ x : R, x = -x → x = 0) (h : Checks (split (toWord q)) c X U) :
    ∃ u : L → R, (∀ l, IsU (u l)) ∧ Valid q 1 u := by
  obtain ⟨v,hv,he⟩ := sound q torsion h
  let f := c.frame torsion h.common
  have mass : ∑ i, f.p i = 1 := c.total
  have hc : InCorner (f.p 0) v := hv
  refine ⟨f.spread ∘ v,fun l => f.spread_unitary mass (hc.values l),?_⟩
  intro e
  have eq : eval (f.p 0) v (q e).lhs = twist (q e).neg (eval (f.p 0) v (q e).rhs) := he e
  rw [f.spread_eval mass hc,f.spread_eval mass hc,eq,f.spread_twist]

end Word.Equality
end Gadget
