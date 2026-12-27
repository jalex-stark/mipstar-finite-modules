import Support.Sec4.Decode
import Mathlib.Data.ZMod.Basic

/-!
# Binary dot-product characters

Every label and every character is indexed by the same space of binary
vectors. Orthogonality follows by translating the character index in one
coordinate where the two tested vectors differ.
-/

noncomputable section
open Finset
namespace Sec4.Characters

abbrev V (m : ℕ) := Fin m → ZMod 2

theorem card (m : ℕ) : Fintype.card (V m) = 2^m := by
  rw [Fintype.card_pi_const, ZMod.card]

theorem size (m : ℕ) : Sign.size (V m) = 2^m := by
  rw [Sign.size, card, Nat.cast_pow, Nat.cast_ofNat]

theorem two_le {m : ℕ} (hm : 1 ≤ m) : 2 ≤ Fintype.card (V m) := by
  rw [card]
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm

variable {m : ℕ}

theorem binary (v : V m) : v + v = 0 := by
  funext i
  exact (by decide : ∀ z : ZMod 2, z + z = 0) (v i)

def bit (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

private theorem cases_bit (z : ZMod 2) : z = 0 ∨ z = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z

theorem bit_add (x y : ZMod 2) : bit (x+y) = bit x * bit y := by
  rcases cases_bit x with rfl | rfl <;> rcases cases_bit y with rfl | rfl <;>
    simp [bit, show (1 : ZMod 2) + 1 = 0 by decide]

def dot (t x : V m) : ZMod 2 := ∑ i, t i * x i

def chi (t x : V m) : ℝ := bit (dot t x)

theorem dot_add (t x y : V m) : dot t (x+y) = dot t x + dot t y := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dot_comm (x y : V m) : dot x y = dot y x := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem chi_sq (t x : V m) : chi t x ^ 2 = 1 := by
  unfold chi bit
  split <;> norm_num

theorem chi_add (t x y : V m) : chi t (x+y) = chi t x * chi t y := by
  rw [chi, dot_add, bit_add]; rfl

theorem chi_add_left (t u x : V m) : chi (t+u) x = chi t x * chi u x := by
  simp only [chi, dot_comm _ x, dot_add, bit_add]

theorem trivial (x : V m) : chi 0 x = 1 := by simp [chi, dot, bit]

def coord (i : Fin m) : V m := fun j => if i = j then 1 else 0

theorem coord_ne (i : Fin m) : coord i ≠ 0 := by
  intro h
  simpa [coord] using congrFun h i

theorem dot_coord (i : Fin m) (x : V m) : dot (coord i) x = x i := by
  simp [dot, coord, ite_mul]

/-- Each coordinate hyperplane is the kernel of a nontrivial character. -/
theorem kernel (i : Fin m) (x : V m) : chi (coord i) x = 1 ↔ x i = 0 := by
  rw [chi, dot_coord]
  by_cases h : x i = 0 <;> norm_num [bit, h]

theorem nontrivial {t : V m} (ht : t ≠ 0) : ∃ x, chi t x = -1 := by
  obtain ⟨i, hi⟩ := not_forall.mp (fun h : ∀ i, t i = 0 => ht (funext h))
  exact ⟨coord i, by simp [chi, dot_comm t _, dot_coord, bit, hi]⟩

private theorem cancel (x y : V m) (hne : x ≠ y) :
    ∑ t, chi t x * chi t y = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (fun h : ∀ i, x i = y i => hne (funext h))
  have flip : chi (coord i) x * chi (coord i) y = -1 := by
    rw [chi, chi, dot_coord, dot_coord]
    have opp (r s : ZMod 2) (h : r ≠ s) : bit r * bit s = -1 := by
      rcases cases_bit r with rfl | rfl <;> rcases cases_bit s with rfl | rfl <;>
        first | contradiction | simp [bit]
    exact opp _ _ hi
  let f := fun t => chi t x * chi t y
  have neg (t : V m) : f (t + coord i) = -f t := by
    unfold f
    rw [chi_add_left, chi_add_left, mul_mul_mul_comm, flip, mul_neg_one]
  have tr : (∑ t, f (t + coord i)) = ∑ t, f t := Equiv.sum_comp (Equiv.addRight _) f
  simp only [neg, sum_neg_distrib] at tr
  change (∑ t, f t) = 0
  linarith only [tr]

theorem ortho (m : ℕ) : Sign.ortho (chi (m := m)) := by
  intro x y
  by_cases h : x = y
  · subst y
    simp [← sq, chi_sq, Sign.size]
  · rw [if_neg h]
    exact cancel x y h

theorem characters (m : ℕ) : Decode.Characters (chi (m := m)) :=
  ⟨ortho m, chi_sq, chi_add⟩

end Sec4.Characters
