import Support.QuotBits

/-!
All nonexceptional columns fix a given vector as soon as the unit and
the letter roots do. Multiplication uses a spare index avoiding the
exceptional column, so this holds through arbitrary products.
-/
noncomputable section
open Sec5.Linearize SteinbergAction
namespace Improve.Bit
variable {S O U : Type} {m : ℕ} {eqs : O → List S × Option (List S)}

theorem generators (P : Presented eqs → Prop)
    (hz : P 0) (hu : P 1) (hs : ∀ s, P (monomial eqs [s]))
    (hadd : ∀ r s, P r → P s → P (r+s))
    (hmul : ∀ r s, P r → P s → P (r*s)) (r : Presented eqs) : P r := by
  obtain ⟨r,rfl⟩ := RingQuot.mkAlgHom_surjective K (equations eqs) r
  induction r using FreeAlgebra.induction with
  | grade0 t =>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) t with ht | ht
    · simpa only [ht,map_zero] using hz
    · simpa only [ht,map_one] using hu
  | grade1 s => simpa only [monomial,freeWord,mul_one] using hs s
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb

variable [AddCommGroup U] (T : Roots m (Presented eqs) U)

def Fixes (u : U) (i : Fin m) (r : Presented eqs) : Prop :=
  ∀ l k : Fin m, l ≠ k → k ≠ i → T.x l k r u = u

theorem fixes (u : U) (i : Fin m) (hu : Fixes T u i 1)
    (hs : ∀ s, Fixes T u i (monomial eqs [s])) (r : Presented eqs) :
    Fixes T u i r := by
  apply generators (Fixes T u i) _ hu hs _ _ r
  · intro l k hlk hki
    have e := T.root_add hlk 0 1 u
    rw [zero_add, hu l k hlk hki] at e
    exact e.symm
  · intro r s hr hs l k hlk hki
    rw [T.root_add hlk,hs l k hlk hki,hr l k hlk hki]
  · intro r s hr hs l k hlk hki
    obtain ⟨j,hji,hjl,hjk⟩ := T.spare i l k
    have e := T.chain hjl.symm hjk hlk r s u
    rw [hr l j hjl.symm hji,hs j k hjk hki,hr l j hjl.symm hji] at e
    exact e.symm

end Improve.Bit
