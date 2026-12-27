import Support.VanishCompare

/-! A conditional comparison tests equality on only two blocks. The
observables from the two questions need not commute with one another.
All assumptions are in the quotient by vanishing normalized errors. -/
noncomputable section
namespace Vanish.Context
open Filter MIPStar.Connes.AltPort Slice
variable {ι A : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}

def select (s a : A → Bool) (x : A) := if s x then a x else false

lemma s_add (x y : controlled f d) : send (x+y) = send x + send y := rfl
lemma s_mul (x y : controlled f d) : send (x*y) = send x * send y := rfl
lemma s_neg (x : controlled f d) : send (-x) = -send x := rfl
lemma s_one : send (1 : controlled f d) = 1 := rfl
set_option maxHeartbeats 600000 in
theorem mask (c : Context f d A) (s a : A → Bool) :
    c.val (select s a) + c.val (select s a) = (1 + c.val s) + (1-c.val s) * c.val a := by
  let u := select s a
  let p : Poly (A → Bool) := [(1,[u]),(1,[u]),(-1,[]),(-1,[s]),(-1,[a]),(1,[s,a])]
  have hp : Play.Law p := fun x => by
    cases hs : s x <;> cases ha : a x <;>
      norm_num [p,Play.value,Play.scalar,Play.phase,u,select,hs,ha]
  let W := fun r => lift f d fun i => c.U i r
  let r := W u + (W u + (-1 + (- W s + (- W a + W s * W a))))
  have e : send r = 0 := by
    apply (eq r 0).mpr
    apply small_bound (b:=fun i => fee (fun _ => 1) p ^ 2 * c.b i)
    · exact c.vanishes.const_mul (fee (fun _ => 1) p ^ 2)
    · intro i
      simp only [r,Subring.coe_add,Subring.coe_neg,Subring.coe_one,Subring.coe_mul,
        Subring.coe_zero,sub_zero,Pi.add_apply,Pi.neg_apply,Pi.one_apply,Pi.mul_apply,W,lift]
      simpa [p,eval,word] using c.law i p hp
  simp only [r,s_add,s_mul,s_neg,s_one] at e
  rw [sub_mul,one_mul]
  apply sub_eq_zero.mp
  calc
    _ = c.val u + (c.val u + (-1 + (- c.val s + (- c.val a + c.val s * c.val a)))) := by
      unfold u; abel
    _ = 0 := e

theorem edge (c c' : Context f d A) (s a t b : A → Bool) (p : Limit f d)
    (hs : c.val s = c'.val t) (hp : p + p = 1 - c.val s)
    (h : c.val (select s a) = c'.val (select t b)) :
    p * c.val a = p * c'.val b := by
  have e := c.mask s a
  rw [h,c'.mask,← hs,add_right_inj,← hp,add_mul,add_mul] at e
  apply sub_eq_zero.mp
  apply torsion
  rw [← add_eq_zero_iff_eq_neg,sub_add_sub_comm,e,sub_self]

end Vanish.Context
