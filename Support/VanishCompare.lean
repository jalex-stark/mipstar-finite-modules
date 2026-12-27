import Support.VanishLaw

/-! Comparison tests in the sequence quotient. No single question or
edge is required to have positive weight uniformly over the instances. -/
noncomputable section
namespace Vanish
open Filter MIPStar.Connes.AltPort Slice
open scoped Topology
variable {ι A : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}

namespace Context
variable (c : Context f d A)

def parity (a b r : A → Bool) (x : A) := Bool.xor (Bool.xor (a x) (b x)) (r x)

theorem constant (n : Bool) : c.val (fun _ => n) = Gadget.twist n 1 := by
  cases n with
  | false =>
    have h := c.identity [fun _ => false] [] (fun x => by simp [Play.scalar,Play.phase])
    simpa [Gadget.twist] using h
  | true =>
    have h := c.opposite [fun _ => true] [] (fun x => by simp [Play.scalar,Play.phase])
    simpa [Gadget.twist] using h

theorem triple (a b r : A → Bool) :
    c.val a * c.val b * c.val r = c.val (parity a b r) := by
  have h := c.identity [a,b,r] [parity a b r] (fun x => by
    cases ha : a x <;> cases hb : b x <;> cases hr : r x <;>
      simp [Play.scalar,Play.phase,parity,ha,hb,hr])
  simpa [mul_assoc] using h

theorem line (a b r : A → Bool) (n : Bool) (ref : Context f d A)
    (h : c.val (parity a b r) = ref.val (fun _ => n)) :
    Gadget.Line n (c.val a) (c.val b) (c.val r) :=
  ⟨c.hermitian _,c.hermitian _,c.hermitian _,c.commute _ _,c.commute _ _,c.commute _ _,
    (c.triple _ _ _).trans (h.trans (ref.constant n))⟩

variable {Q Ω : ι → Type}
variable (W : ∀ i, Play.Index (Q i) A → UnitaryMatrix (d i)) (b : ∀ i, Q i → ℝ)
    (hW : ∀ i j, (W i j).val.IsHermitian) (hb : ∀ i q, Play.ContextCost (W i) q (b i q))

def good (q : ∀ i, Q i) (e : Vanish.Decays (fun i => b i (q i)) f)
    (hU : ∀ i j, (W i j).val.IsHermitian) (hC : ∀ i t, Play.ContextCost (W i) t (b i t)) :
    Context f d A where
  U i := Play.read (W i) (q i)
  b i := b i (q i)
  vanishes := e
  herm i a := hU i (q i,a)
  law i := (hC i (q i)).2

theorem compare (q r : ∀ i, Q i) (a z : A → Bool)
    (hq : Vanish.Decays (fun i => b i (q i)) f) (hr : Vanish.Decays (fun i => b i (r i)) f)
    (he : Vanish.Decays (fun i => (Sec7.matrixTrace (Fin (d i))).Q
      ((W i (q i,a)).val - (W i (r i,z)).val)) f) :
    (good W b q hq hW hb).val a = (good W b r hr hW hb).val z := by
  apply (eq _ _).mpr
  apply small_bound he
  exact fun _ => le_of_eq (normalized _)

end Context
end Vanish
