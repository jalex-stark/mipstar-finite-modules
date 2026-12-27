import Support.Sec5.Linearize
import Mathlib.Data.Fintype.Pigeonhole

/-!
Nonhalting direction of the two-stack clock. Everything except the
pigeonhole step happens in the presented algebra itself. We use only
the aB zero rule.
-/
namespace ClockRun
open Sec5.Linearize
variable {R : Type} [Ring R]

/-- Z includes the stacks and C, q and h are the two control modes.
A is allowed to absorb an arbitrary common left context. -/
structure Run (W : R) where
  A : R
  B : R
  a : R
  b : R
  c : R
  Z : ℕ → R
  q : ℕ → R
  h : ℕ → R
  start : W = A * (B * (Z 0 * q 0))
  step : ∀ i, Z i * q i = a * b * (Z (i+1) * q (i+1))
  enter : ∀ i, Z i * q i = Z i * h i
  cancel : ∀ i, a * b * h i = c * h i
  kill : ∀ i, a * B * h i = 0
  ab : Commute a b
  aB : Commute a B
  ac : Commute a c
  bc : Commute b c
  Bc : Commute B c
  aZ : ∀ i, Commute a (Z i)
  bZ : ∀ i, Commute b (Z i)
  BZ : ∀ i, Commute B (Z i)

namespace Run
variable {W : R} (r : Run W)

theorem ordinary (i : ℕ) : r.Z 0 * r.q 0 = (r.a*r.b)^i * (r.Z i * r.q i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ih,r.step i,pow_succ,mul_assoc ((r.a*r.b)^i)]

theorem pairs (i j : ℕ) : (r.a*r.b)^j * r.h i = r.c^j * r.h i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_assoc,r.cancel,
      ← mul_assoc,((r.ac.mul_left r.bc).pow_left j).eq,mul_assoc,ih,← mul_assoc,← pow_succ']

theorem mismatch (i : ℕ) : r.a*r.B * ((r.a*r.b)^i * (r.Z i * r.q i)) = 0 := by
  rw [r.enter i,← mul_assoc ((r.a*r.b)^i),
    (((r.aZ i).mul_left (r.bZ i)).pow_left i).eq,mul_assoc (r.Z i),r.pairs,
    ← mul_assoc (r.a * r.B),((r.aZ i).mul_left (r.BZ i)).eq,mul_assoc,
    ← mul_assoc (r.a * r.B),((r.ac.mul_left r.Bc).pow_right i).eq,
    mul_assoc (r.c ^ i),r.kill,mul_zero,mul_zero]

theorem shifted (i d : ℕ) :
    r.a ^ (d+1+i) * (r.B * (r.b ^ i * (r.Z i * r.q i))) = 0 := by
  rw [pow_add,pow_succ,mul_assoc,mul_assoc (r.a ^ d),← mul_assoc (r.a ^ i),
    (r.aB.pow_left i).eq,mul_assoc r.B,← mul_assoc (r.a ^ i),
    ← r.ab.mul_pow,← mul_assoc r.a,r.mismatch,mul_zero]

omit [Ring R] in
theorem periodic (f : ℕ → R) {M : Type} [Finite M] (g : R → M) :
    ∃ i d : ℕ, g (f i) = g (f (d+1+i)) := by
  obtain ⟨x,y,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (g ∘ f)
  cases lt_or_gt_of_ne h with
  | inl l => exact ⟨x,y-x-1,by rw [show y-x-1+1+x = y by omega]; exact e⟩
  | inr l => exact ⟨y,x-y-1,by rw [show x-y-1+1+y = x by omega]; exact e.symm⟩

include r in
theorem vanish (M : Type) [Finite M] [AddCommGroup M] [Module R M] (v : M) :
    W • v = 0 := by
  obtain ⟨i,d,e⟩ := periodic (fun n => r.a ^ n) (fun a (x : M) => a • x)
  have h : r.B * (r.Z 0 * r.q 0) = r.a ^ i * (r.B * (r.b^i * (r.Z i * r.q i))) := by
    rw [r.ordinary i,r.ab.mul_pow,mul_assoc (r.a ^ i),← mul_assoc r.B,
      (r.aB.pow_left i).symm.eq,mul_assoc]
  rw [r.start,h,mul_smul,mul_smul (r.a^i),congrFun e _,← mul_smul (r.a ^ (d+1+i)),r.shifted,
    zero_smul,smul_zero]

end Run
theorem no_detection {S O : Type} {eqs : O → List S × Option (List S)} {w : List S}
    (r : Run (monomial eqs w)) : ¬ ModuleDetected eqs w := by
  rintro ⟨M,fin,add,md,v,live⟩
  exact live (r.vanish M v)

end ClockRun
