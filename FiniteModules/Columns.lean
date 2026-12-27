import FiniteModules.BinarySum
import FiniteModules.SpellEval

/-! All four tuple laws on the last column in a detecting finite model.
The coefficient in the adjacent equation multiplies the suffix on the left. -/
noncomputable section
namespace FiniteModules.Columns
open Blocks Elementary Spelling Sec4.Characters
open Sec5.Linearize (K Presented monomial)
open Improve.Bit.Canonical (Letter Pair Base Index input off coeff)
attribute [local simp] top α β ζ last

variable {m : ℕ} {S O R F : Type} [Ring R] {eqs : O → List S × Option (List S)}
    (φ : Presented eqs →+* R) (w : List S)

def line (i : Fin m) := t (top i) last (value φ w)
def Z (v : V m) := BinarySum.label (line φ w) v

theorem basis (i : Fin m) : Z φ w (coord i) = line φ w i :=
  BinarySum.basis _ i

theorem pairs (i j : Fin m) : line φ w i * line φ w j = line φ w j * line φ w i :=
  Elementary.disjoint (by simp) (by simp) (by simp) (by simp) _ _

theorem nonzero (i : Fin m) (h : φ (monomial eqs w) ≠ 0) : Z φ w (coord i) ≠ 1 := by
  rw [basis,line]
  intro he
  have e := congrArg Units.val he
  rw [Elementary.val (show top i ≠ last by simp),Units.val_one,add_eq_left] at e
  have hi := congrArg (fun M => M (top i) last) e
  simp only [Matrix.single_apply_same,Matrix.zero_apply] at hi
  exact h hi

variable [Algebra K R]

theorem twice (i : Fin m) : line φ w i * line φ w i = 1 :=
  (inv_eq_iff_mul_eq_one.mp (Blocks.self_inv _ _ _))

theorem add (v z : V m) : Z φ w (v+z) = Z φ w v * Z φ w z :=
  BinarySum.add _ (twice φ w) (pairs φ w) v z

theorem square (v : V m) : Z φ w v * Z φ w v = 1 :=
  BinarySum.square _ (twice φ w) (pairs φ w) v

omit [Algebra K R] in
lemma move {i j : Fin m} (ij : i ≠ j) (r : R) :
    t (top i) (top j) r * line φ w j * (t (top i) (top j) r)⁻¹ =
      t (top i) last (r * value φ w) * line φ w j := by
  rw [line,Elementary.chain (top_ne ij) (by simp) (by simp),mul_assoc,
    mul_assoc,mul_inv_cancel,mul_one]

omit [Algebra K R] in
lemma untouched {i j k : Fin m} (ij : i ≠ j) (jk : j ≠ k) (r : R) :
    t (top i) (top j) r * line φ w k * (t (top i) (top j) r)⁻¹ = line φ w k := by
  rw [line,Elementary.disjoint (top_ne ij) (by simp) (by simp) (top_ne jk),
    mul_assoc,mul_inv_cancel,mul_one]

theorem constant (p : Pair m) (v : V m) :
    ambient φ m (p,none) * Z φ w v * (ambient φ m (p,none))⁻¹ =
      Z φ w (RankTail.transv p.val.1 p.val.2 v) := by
  apply BinarySum.action _ (twice φ w) (pairs φ w) _ (RankTail.tr _ _ p.property)
  intro i
  change t (top p.val.1) (top p.val.2) (φ 1) * line φ w i *
    (t (top p.val.1) (top p.val.2) (φ 1))⁻¹ = Z φ w (RankTail.transv _ _ (coord i))
  rw [map_one]
  by_cases hi : p.val.2 = i
  · subst i
    have h : RankTail.transv p.val.1 p.val.2 (coord p.val.2) =
        coord p.val.1 + coord p.val.2 := by
      rw [add_comm]
      simp [RankTail.transv,coord]
      rfl
    rw [move φ w p.property,one_mul,h,add,basis,basis]
    rfl
  · have h : RankTail.transv p.val.1 p.val.2 (coord i) = coord i := by
      simp [RankTail.transv,coord,Ne.symm hi]
      rfl
    rw [untouched φ w p.property hi,h,basis]

omit [Algebra K R] in
theorem stab {b : Fin m} (p : Base S b) :
    ambient φ m p.val * Z φ w (coord b) * (ambient φ m p.val)⁻¹ = Z φ w (coord b) := by
  rw [basis]
  exact untouched φ w p.val.1.property p.property _

omit [Algebra K R] in
theorem adjacent (s : S) {i j : Fin m} (ij : i ≠ j) :
    ambient φ m (off ij,some s) * Z φ w (coord j) * (ambient φ m (off ij,some s))⁻¹ =
      Z φ (s::w) (coord i) * Z φ w (coord j) := by
  rw [basis,basis]
  change t (top i) (top j) (φ (coeff eqs (some s))) * line φ w j *
    (t (top i) (top j) (φ (coeff eqs (some s))))⁻¹ = _
  rw [move φ w ij]
  unfold line
  rw [value_cons]

variable [Field F] [Algebra F R]

omit [Algebra K R] in
theorem central (u : H m S F) (v : V m) :
    Z φ w v * U φ F m u = U φ F m u * Z φ w v := by
  symm
  apply BinarySum.comm
  intro i
  have h₁ : src u.1 ≠ last := by
    rcases u with ⟨i|u|u|u,a⟩ <;> simp [src]
  have h₂ : dst u.1 ≠ top i := by
    rcases u with ⟨i|u|u|u|u,a⟩ <;> simp [dst]
  exact Elementary.disjoint (apart _) (by simp) h₁ h₂ _ _

theorem evaluate (v : V m) : eval (U φ F m) (spell w v) = Z φ w v := by
  unfold spell Z BinarySum.label
  generalize List.finRange m = l
  induction l with
  | nil => exact empty _
  | cons i l ih =>
    rw [List.flatMap_cons,append,ih,BinarySum.cons,BinarySum.pick]
    split
    · rw [empty]
    · rw [finish_val]; rfl

end FiniteModules.Columns
