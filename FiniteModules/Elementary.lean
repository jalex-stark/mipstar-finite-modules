import FiniteModules.Constants
import Mathlib.Data.Matrix.Basis

/-! The elementary matrix image works over arbitrary associative rings.
All columns act on the left. The only place using the prime field is the
binary multiplication table. -/
noncomputable section
namespace FiniteModules.Elementary
open Sec4.Characters Sec5.Linearize Improve.Bit Improve.Bit.Canonical Improve.Bit.Binary
open Matrix

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R] {m : ℕ}

abbrev UnitMat (I R : Type) [Fintype I] [DecidableEq I] [Ring R] := (Matrix I I R)ˣ

lemma product {i j : I} (ij : i ≠ j) (a b : R) :
    (1 + single i j a) * (1 + single i j b) = 1 + single i j (a+b) := by
  rw [add_mul,one_mul,mul_add,mul_one,single_mul_single_of_ne _ _ _ _ ij.symm,
    add_zero,add_assoc,add_comm (single i j b),single_add]

def t (i j : I) (a : R) : UnitMat I R :=
  if ij : i ≠ j then
    ⟨1 + single i j a, 1 + single i j (-a),
     by rw [product ij,add_neg_cancel,single_zero,add_zero],
     by rw [product ij,neg_add_cancel,single_zero,add_zero]⟩
  else 1

lemma val {i j : I} (ij : i ≠ j) (a : R) :
    (t i j a).val = 1 + single i j a := by rw [t,dif_pos ij]

lemma zero (i j : I) : t i j (0 : R) = 1 := by
  by_cases ij : i ≠ j
  · apply Units.ext
    rw [val ij,single_zero,add_zero,Units.val_one]
  · rw [t,dif_neg ij]

lemma add {i j : I} (ij : i ≠ j) (a b : R) : t i j (a+b) = t i j a * t i j b := by
  apply Units.ext
  rw [Units.val_mul,val ij,val ij,val ij,product ij]

lemma disjoint {i j k l : I} (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k)
    (a b : R) : t i j a * t k l b = t k l b * t i j a := by
  apply Units.ext
  simp only [Units.val_mul,val ij,val kl,add_mul,one_mul,mul_add,mul_one,
    single_mul_single_of_ne _ _ _ _ jk, single_mul_single_of_ne _ _ _ _ il.symm, add_zero]
  ac_rfl

lemma chain {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : R) :
    t i j a * t j k b = t i k (a*b) * (t j k b * t i j a) := by
  apply Units.ext
  simp only [Units.val_mul,val ij,val jk,val ik,add_mul,one_mul,mul_add,mul_one,
    single_mul_single_same,single_mul_single_of_ne _ _ _ _ ik.symm,
    single_mul_single_of_ne _ _ _ _ jk.symm,add_zero]
  ac_rfl

lemma comm {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : R) :
    t i j a * t j k b * (t j k b * t i j a)⁻¹ = t i k (a*b) := by
  rw [chain ij jk ik,mul_inv_cancel_right]

def system {A : Type} [Ring A] (φ : A →+* R) (hm : 4 ≤ m) :
    Improve.Bit.System m A (UnitMat (Fin m) R) where
  rank := hm
  x i j a := t i j (φ a)
  root_add ij a b := by rw [map_add,add ij]
  disjoint ij kl il jk a b := disjoint ij kl il jk _ _
  chain ij jk ik a b := by rw [map_mul,chain ij jk ik]

variable (R) [Algebra K R]

def block (g : Auto m) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => algebraMap K R (g (coord j) i)

lemma block_one : block R (AddEquiv.refl (V m)) = 1 := by
  ext i j
  simp [block,coord,one_apply,eq_comm]

lemma block_mul (g u : Auto m) : block R (g.trans u) = block R u * block R g := by
  ext i j
  change algebraMap K R (u (g (coord j)) i) = _
  have h := coords (g (coord j))
  rw [ext_sum] at h
  conv_lhs => rw [← h,map_sum,Finset.sum_apply,map_sum]
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rcases bit_cases (g (coord j) k) with hk | hk <;> simp [block,hk]

def constant (g : Auto m) : UnitMat (Fin m) R :=
  ⟨block R g,block R g.symm,by rw [← block_mul,AddEquiv.symm_trans_self,block_one],
    by rw [← block_mul,AddEquiv.self_trans_symm,block_one]⟩

lemma constant_tr (p : Pair m) :
    constant R (BinaryTable.transvection p) = t p.val.1 p.val.2 (1 : R) := by
  apply Units.ext
  rw [val p.property]
  ext i j
  change algebraMap K R (RankTail.transv p.val.1 p.val.2 (coord j) i) = _
  simp only [RankTail.transv,Pi.add_apply,map_add,add_apply,one_apply,single_apply,coord]
  by_cases h : p.val.1 = i <;> by_cases h' : p.val.2 = j <;> simp [h,h',eq_comm]
  grind

variable {R} {S O : Type} {eqs : O → List S × Option (List S)}
    {l : ℕ} {rel : Fin l → List (Symbols m S)}

def letter (m : ℕ) (φ : Presented eqs →+* R) (p : Letter m S) : UnitMat (Fin m) R :=
  t p.1.val.1 p.1.val.2 (φ (coeff eqs p.2))

theorem holds (hm : 4 ≤ m) (models : BinaryTable.Models eqs rel)
    (φ : Presented eqs →+* R) :
    Present.Holds (letter m φ) (Sec7.Prepared.presentation rel) := by
  apply models _ (system φ hm) (constant R)
  refine ⟨Units.ext (block_one R),fun g u => Units.ext (block_mul R g u),fun p => ?_⟩
  change constant R _ = t _ _ (φ 1)
  rw [map_one,constant_tr]

lemma same_coeff (eqs : O → List S × Option (List S)) (s : Option S) :
    coeff eqs s = coefficient eqs s := by
  cases s
  · simp [coeff,coefficient,monomial,freeWord]
  · rfl

theorem inj (long : Long eqs) : Function.Injective (letter m (RingHom.id (Presented eqs))) := by
  rintro ⟨⟨⟨i,j⟩,ij⟩,s⟩ ⟨⟨⟨k,l⟩,kl⟩,u⟩ h
  change t i j (coeff eqs s) = t k l (coeff eqs u) at h
  have he := congrArg Units.val h
  rw [val ij,val kl,add_right_inj,same_coeff,same_coeff] at he
  have hit := congrArg (fun M => M i j) he
  simp only [single_apply_same,single_apply] at hit
  split at hit
  · next hk =>
      obtain ⟨rfl,rfl⟩ := hk
      have := (separated long).1 (show coefficient eqs s = coefficient eqs u by simpa using hit)
      subst u
      rfl
  · exact False.elim ((separated long).2 _ hit)

theorem distinct (hm : 4 ≤ m) (long : Long eqs) (models : BinaryTable.Models eqs rel) :
    Function.Injective (PresentedGroup.of (rels := Sec7.Prepared.presentation rel)) := by
  have h := holds hm models (RingHom.id (Presented eqs))
  intro i j e
  apply inj (m := m) long
  have he := congrArg (PresentedGroup.toGroup h) e
  rwa [PresentedGroup.toGroup.of h,PresentedGroup.toGroup.of h] at he

end FiniteModules.Elementary
