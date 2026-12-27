import Support.VanishMask

/-! Every subset of the answer alphabet gives a projection in the
limit. The conditional-comparison law gives finite additivity. -/
noncomputable section
namespace Vanish
open Filter
variable {ι A : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}

theorem cancel {x y : Limit f d} (h : x+x = y+y) : x = y := by
  apply sub_eq_zero.mp
  apply torsion
  rw [← add_eq_zero_iff_eq_neg,sub_add_sub_comm,h,sub_self]

theorem halves (x : Limit f d) : ∃ y : Limit f d, y+y=x := by
  obtain ⟨a,rfl⟩ := onto x
  let s := (2:ℂ)⁻¹
  let z : controlled f d := ⟨s • a.val,by
    intro y h
    obtain ⟨u,v⟩ := a.property y h
    rw [smul_mul_assoc,mul_smul_comm]
    exact ⟨scale s u,scale s v⟩⟩
  refine ⟨send z,congrArg send (show z+z=a from ?_)⟩
  apply Subtype.ext
  change (s • a.val) + (s • a.val) = a.val
  rw [← add_smul,show s+s=1 by unfold s; norm_num,one_smul]

namespace Context
variable (c : Context f d A) (s a : A → Bool)

def proj := (halves (1 - c.val s)).choose
theorem twice : c.proj s + c.proj s = 1 - c.val s := (halves (1 - c.val s)).choose_spec
theorem selfAdj : star (c.proj s) = c.proj s := by
  apply cancel
  rw [← star_add,c.twice,star_sub,star_one,(c.hermitian s).sa]

theorem select_proj :
    c.proj s * c.val a = c.val (select s a) - 1 + c.proj s := by
  apply cancel
  rw [← add_mul,c.twice,add_add_add_comm,c.twice,sub_add_sub_comm,c.mask]
  abel

theorem on (h : ∀ x, s x = true → a x = true) : c.proj s * c.val a = -(c.proj s) := by
  have e : select s a = s := by
    funext x
    cases k : s x <;> simp [select,k,h]
  rw [c.select_proj,e]
  have g := c.twice s
  calc
    _ = - (1-c.val s) + c.proj s := by abel
    _ = _ := by rw [← g]; abel

theorem off (h : ∀ x, s x = true → a x = false) : c.proj s * c.val a = c.proj s := by
  have e : select s a = fun _ => false := by
    funext x
    cases k : s x <;> simp [select,k,h]
  rw [c.select_proj,e,c.constant]
  simp [Gadget.twist]

theorem disjoint (h : ∀ x, s x = true → a x = false) : c.proj s * c.proj a = 0 := by
  apply cancel
  rw [← mul_add,c.twice,mul_sub,mul_one,c.off s a h,sub_self,add_zero]

theorem idemp : c.proj s * c.proj s = c.proj s := by
  apply cancel
  rw [← mul_add,c.twice,mul_sub,mul_one,c.on s s (fun _ h => h),sub_neg_eq_add,c.twice]

theorem union (h : ∀ x, s x = true → a x = false) :
    c.proj (fun x => s x || a x) = c.proj s + c.proj a := by
  have e : c.val (fun x => s x || a x) = c.val s * c.val a := by
    have r := c.identity [fun x => s x || a x] [s,a] (by
      intro x
      cases k : s x
      · simp [Play.scalar,Play.phase,k]
      · simp [Play.scalar,Play.phase,k,h x k])
    simpa using r
  apply cancel
  rw [c.twice,e,add_add_add_comm,c.twice,c.twice]
  have r := congrArg (fun t => t + t) (c.off s a h)
  dsimp only at r
  rw [← add_mul,c.twice,sub_mul,one_mul] at r
  calc
    _ = (c.val a - c.val s * c.val a) + (1-c.val a) := by abel
    _ = _ := by rw [r]


end Context
end Vanish
