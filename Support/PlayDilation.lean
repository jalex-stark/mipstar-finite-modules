import Support.PlayLift
import Mathlib.Analysis.Matrix.Order

/-! A PVM on (|A|+1) copies of the local space for each POVM. -/
noncomputable section
namespace Play
open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder

structure POVM (A n : Type) [Fintype A] [Fintype n] [DecidableEq n] where
  E : A → Mat n
  pos : ∀ i, (E i).PosSemidef
  full : ∑ i, E i = 1

namespace POVM
variable {A n : Type} [Fintype A] [Fintype n] [DecidableEq n]

abbrev Aux (A n : Type) [Fintype A] [Fintype n] := Fin (Fintype.card (Option A × n))

def index (a : Option A) (i : n) : Aux A n := Fintype.equivFin _ (a,i)
def inc (a : Option A) : Matrix (Aux A n) n ℂ := of fun j i => if j = index a i then 1 else 0

theorem product (a b : Option A) :
    (inc a : Matrix (Aux A n) n ℂ)ᴴ * inc (n:=n) b = if a = b then 1 else 0 := by
  ext i j
  by_cases h : a = b
  · subst b
    simp [Matrix.mul_apply,inc,apply_ite,index,one_apply,eq_comm]
  · simp [Matrix.mul_apply,inc,apply_ite,index,h,Ne.symm h]

theorem iso (a : Option A) : (inc a : Matrix (Aux A n) n ℂ)ᴴ * inc (n:=n) a = 1 :=
  (product a a).trans (if_pos rfl)

variable (p : POVM A n)
lemma factor (a : A) : ∃ R : Mat n, p.E a = Rᴴ * R := by
  have h : 0 ≤ p.E a := Matrix.nonneg_iff_posSemidef.mpr (p.pos a)
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h

def tag (z : A) (i : Aux A n) := ((Fintype.equivFin _).symm i).1.getD z

omit [DecidableEq n] in
theorem hits (z a b : A) : (PVM.diag (tag (n:=n) z)).P a * inc (some b) =
    if b = a then inc (some b) else 0 := by
  ext i j
  by_cases ei : i = index (some b) j
  · subst i
    by_cases e : b=a <;> simp [PVM.diag,diagonal_mul,inc,tag,index,e]
  · by_cases e : b=a
    · subst a; simp [PVM.diag,diagonal_mul,inc,ei]
    · simp [PVM.diag,diagonal_mul,inc,ei,e]

theorem dilate (z : A) :
    ∃ q : PVM A (Aux A n), ∀ a, (inc (none : Option A))ᴴ * q.P a * inc none = p.E a := by
  choose R hR using p.factor
  let J : Matrix (Aux A n) n ℂ := inc none
  let V := ∑ a, inc (n:=n) (some a) * R a
  have e (b : Option A) :
      (inc (n:=n) b)ᴴ * V = ∑ a, if b = some a then R a else 0 := by
    simp only [V,Matrix.mul_sum,← Matrix.mul_assoc,product,ite_mul,Matrix.one_mul,Matrix.zero_mul]
  have f (a : A) : (inc (n:=n) (some a))ᴴ * V = R a := by simp [e]
  have r (a : A) : Vᴴ * inc (n:=n) (some a) = (R a)ᴴ := by
    simpa using congrArg Matrix.conjTranspose (f a)
  have h : Vᴴ * V = 1 := by
    conv_lhs => rhs; unfold V
    simp only [Matrix.mul_sum,← Matrix.mul_assoc,r,← hR,p.full]
  have perp : Jᴴ * V = 0 := by simp [J,e]
  obtain ⟨U,hU,sq,uv⟩ := swap J V (iso _) h perp
  let P := PVM.diag (tag (n:=n) z)
  have hit (a : A) : P.P a * V = inc (n:=n) (some a) * R a := by
    simp only [P,V,Matrix.mul_sum,← Matrix.mul_assoc,hits]
    rw [Finset.sum_eq_single_of_mem a (mem_univ a)]
    · simp
    · intro b _ hba; simp [hba]
  have vu : Jᴴ * U = Vᴴ := by simpa [hU] using congrArg Matrix.conjTranspose uv
  refine ⟨P.rotate U hU sq,fun a => ?_⟩
  change Jᴴ * (U * P.P a * U) * J = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,vu,Matrix.mul_assoc _ U J,uv,
    Matrix.mul_assoc,hit,← Matrix.mul_assoc,r,← hR]

end POVM
end Play
