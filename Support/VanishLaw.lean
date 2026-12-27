import Support.VanishLimit
import Support.PlayExtract

/-! A sequence of good contexts gives exact word identities. Both the
question set and the particular question may vary with the instance. -/
noncomputable section
namespace Vanish
open Filter MIPStar.Connes.AltPort Slice
open scoped Topology
variable {ι A : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}

theorem small_bound {x : Seq d} {b : ι → ℝ} (hb : Vanish.Decays b f)
    (le : ∀ i, rectHSNorm (d i) (x i)^2 ≤ b i) : Small f d x := by
  refine Sec7.Smooth.rapid_squeeze (fun i => rectHSNorm_nonneg _ _)
    (fun i => Real.le_sqrt_of_sq_le (le i)) ?_
  exact hb.sqrt

structure Context (f : Vanish.Gauge ι) (d : ι → ℕ) (A : Type) where
  U : ∀ i, (A → Bool) → UnitaryMatrix (d i)
  b : ι → ℝ
  vanishes : Vanish.Decays b f
  herm : ∀ i a, (U i a).val.IsHermitian
  law : ∀ i p, Play.Law p → rectHSNorm (d i) (eval (U i) p)^2 ≤ fee (fun _ => 1) p ^ 2 * b i

namespace Context
variable (c : Context f d A)

def val (a : A → Bool) := sign f d (fun i => c.U i a)
def prod (v : List (A → Bool)) := lift f d (fun i => word (c.U i) v)

lemma hermitian (a : A → Bool) : Gadget.Obs (c.val a) :=
  obs f d _ (fun i => c.herm i a)

lemma product (v : List (A → Bool)) : send (c.prod v) = (v.map c.val).prod := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    rfl

theorem identity (v w : List (A → Bool))
    (h : ∀ a, Play.scalar a v = Play.scalar a w) : (v.map c.val).prod = (w.map c.val).prod := by
  let p : Poly (A → Bool) := [(1,v),(-1,w)]
  have hp : Play.Law p := fun a => by simp [p,Play.value,h a]
  rw [← c.product,← c.product,eq]
  apply small_bound (b:=fun i => fee (fun _ => 1) p ^ 2 * c.b i)
  · exact c.vanishes.const_mul (fee (fun _ => 1) p ^ 2)
  · intro i
    change rectHSNorm _ ((word (c.U i) v).val - (word (c.U i) w).val)^2 ≤ _
    simpa only [p,eval,one_smul,neg_smul,add_zero,sub_eq_add_neg] using c.law i p hp

theorem opposite (v w : List (A → Bool))
    (h : ∀ a, Play.scalar a v = -Play.scalar a w) : (v.map c.val).prod = -(w.map c.val).prod := by
  let p : Poly (A → Bool) := [(1,v),(1,w)]
  have hp : Play.Law p := fun a => by simp [p,Play.value,h a]
  rw [← c.product,← c.product]
  apply (eq (c.prod v) (-(c.prod w))).mpr
  apply small_bound (b:=fun i => fee (fun _ => 1) p ^ 2 * c.b i)
  · exact c.vanishes.const_mul (fee (fun _ => 1) p ^ 2)
  · intro i
    change rectHSNorm _ ((word (c.U i) v).val - -(word (c.U i) w).val)^2 ≤ _
    simpa only [p,eval,one_smul,add_zero,sub_neg_eq_add] using c.law i p hp

theorem commute (a b : A → Bool) : Commute (c.val a) (c.val b) := by
  have h := c.identity [a,b] [b,a] (fun x => by simp [Play.scalar,mul_comm])
  simpa only [Commute,SemiconjBy,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using h

end Context
end Vanish
