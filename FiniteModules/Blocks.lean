import FiniteModules.Elementary
import FiniteModules.Heis

/-! The actual top, middle and last indices. Elementary matrix realizations
of all the tables in the auxiliary presentation. -/
noncomputable section
namespace FiniteModules.Blocks
open Parameters Elementary Sec5.Linearize Improve.Bit.Canonical

abbrev Space (m : ℕ) := Fin m ⊕ Fin 4
abbrev top {m : ℕ} (i : Fin m) : Space m := .inl i
abbrev α {m : ℕ} : Space m := .inr 0
abbrev β {m : ℕ} : Space m := .inr 1
abbrev ζ {m : ℕ} : Space m := .inr 2
abbrev last {m : ℕ} : Space m := .inr 3

variable {I S O F R : Type} {m : ℕ} [Ring R]

abbrev A (i : Fin m) : Axis m S := .inl i
abbrev B : Axis m S := .inr (.inl ())
abbrev C : Axis m S := .inr (.inr (.inl ()))
abbrev D (s : Option S) : Axis m S := .inr (.inr (.inr (.inl s)))
abbrev E : Axis m S := .inr (.inr (.inr (.inr ())))

def src : Axis m S → Space m
  | .inl i => top i
  | .inr (.inl _) => α
  | .inr (.inr (.inl _)) => β
  | .inr (.inr (.inr _)) => ζ

def dst : Axis m S → Space m
  | .inl _ => α
  | .inr (.inl _) => β
  | .inr (.inr (.inl _)) => ζ
  | .inr (.inr (.inr (.inl _))) => α
  | .inr (.inr (.inr (.inr _))) => last

lemma apart (i : Axis m S) : src i ≠ dst i := by
  rcases i with i | u | u | s | u <;> simp [src,dst,top,α,β,ζ,last]

lemma no_reverse (i j : Axis m S) : dst i = src j → src i ≠ dst j := by
  rcases i with i | u | u | s | u <;> rcases j with j | v | v | t | v <;>
    simp [src,dst,top,α,β,ζ,last]

def pad : Matrix (Fin m) (Fin m) R →* Matrix (Space m) (Space m) R where
  toFun M := Matrix.fromBlocks M 0 0 1
  map_one' := Matrix.fromBlocks_one
  map_mul' := by intros; simp [Matrix.fromBlocks_multiply]

def includeTop : UnitMat (Fin m) R →* UnitMat (Space m) R := Units.map pad

lemma includeTop_t {i j : Fin m} (ij : i ≠ j) (a : R) :
    includeTop (t i j a) = t (top i) (top j) a := by
  apply Units.ext
  change Matrix.fromBlocks (t i j a).val 0 0 1 = _
  rw [Elementary.val ij,Elementary.val (show top i ≠ top j from fun e => ij (Sum.inl.inj e))]
  ext (k|k) (l|l) <;> simp [Matrix.fromBlocks,Matrix.one_apply,Matrix.single_apply,top]

lemma twice {R : Type} [Ring R] [Algebra K R] (r : R) : r+r = 0 := by
  have h : (1:R) + 1 = 0 := by
    simpa using congrArg (algebraMap K R) (show (1:K)+1 = 0 by decide)
  rw [← one_mul r,← add_mul,h,zero_mul]

lemma self_inv [Algebra K R] [Fintype I] [DecidableEq I] (i j : I) (r : R) :
    (t i j r)⁻¹ = t i j r := by
  by_cases ij : i ≠ j
  · apply inv_eq_of_mul_eq_one_right
    rw [← Elementary.add ij,twice,Elementary.zero]
  · simp [t,ij]

variable {eqs : O → List S × Option (List S)} (φ : Presented eqs →+* R)

def ambient (m : ℕ) (p : Letter m S) :=
  t (top p.1.val.1) (top p.1.val.2) (φ (coeff eqs p.2))

theorem ambient_law {l : ℕ} {rel : Fin l → List (Symbols m S)} [Algebra K R]
    (hm : 4 ≤ m) (models : BinaryTable.Models eqs rel) :
    Present.Holds (ambient φ m) (Sec7.Prepared.presentation rel) := by
  have e := Present.descends (Elementary.holds hm models φ) includeTop
  have he : (fun p => includeTop (Elementary.letter m φ p)) = ambient φ m :=
    funext fun p => includeTop_t p.1.property _
  rwa [he] at e

def factor : Axis m S → R
  | .inr (.inr (.inr (.inl s))) => φ (coeff eqs s)
  | _ => 1

variable [Field F] [Algebra F R]

def root (i j : Space m) (r : R) (a : F) := t i j (algebraMap F R a * r)

lemma root_add {i j : Space m} (ij : i ≠ j) (r : R) :
    Heis.Additive (root (F := F) i j r) := by
  intro a b
  rw [root,root,root,map_add,add_mul,Elementary.add ij]

lemma chain {i j k : Space m} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (r s : R) :
    Heis.Pair (root (F := F) i j r) (root j k s) (root i k (r*s)) := by
  refine ⟨root_add ik _,fun a b => Elementary.disjoint ik ij ij ik.symm _ _,
    fun a b => Elementary.disjoint ik jk ik jk.symm _ _,?_⟩
  intro a b
  unfold root
  have h : algebraMap F R a * r * (algebraMap F R b * s) =
      algebraMap F R (a*b) * (r*s) := by
    rw [map_mul,mul_assoc,← mul_assoc r,(Algebra.commutes b r).symm]
    simp only [mul_assoc]
  rw [Elementary.chain ij jk ik,h]

def axesMap (m : ℕ) (p : Axis m S × F) :=
  root (src p.1) (dst p.1) (factor φ p.1) p.2

theorem laws [Algebra K F] : Heis.Laws (axesMap (F := F) φ m) := by
  have e (i) : Heis.axis (axesMap (F := F) φ m) i =
      root (src i) (dst i) (factor φ i) := rfl
  refine ⟨fun i => by rw [e]; exact root_add (apart i) _,fun i j => ?_⟩
  rw [Heis.center,e,e]
  by_cases h : dst i = src j
  · have e := chain (F := F) (apart i) (show dst i ≠ dst j by rw [h]; exact apart j)
      (no_reverse i j h) (factor φ i) (factor φ j)
    rw [h] at e
    rw [h]
    exact e.canonical
  by_cases h' : dst j = src i
  · have e := chain (F := F) (apart j) (show dst j ≠ dst i by rw [h']; exact apart i)
      (no_reverse j i h') (factor φ j) (factor φ i)
    rw [h'] at e
    rw [h']
    exact (e.reverse twice).canonical
  · exact (Heis.commute (U := root (F := F) (src i) (dst i) (factor φ i))
      (V := root (src j) (dst j) (factor φ j))
      (fun _ _ => Elementary.disjoint (apart i) (apart j) (Ne.symm h') h _ _)).canonical

end FiniteModules.Blocks
