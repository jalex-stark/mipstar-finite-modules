import Support.QuotRoot
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The alphabet contains the unit and all the formal ring generators on
each off-diagonal position. The exceptional coordinate is arbitrary. -/
noncomputable section
open Sec5 Sec5.Tables Sec5.Linearize Sec4.Characters Sec7 Stabilizer
namespace Improve.Bit.Canonical
variable {S O : Type} {m : ℕ} {Λ : Type*}

abbrev Pair (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}
abbrev Letter (m : ℕ) (S : Type) := Pair m × Option S
abbrev Base (S : Type) (b : Fin m) := {g : Letter m S // g.1.val.2 ≠ b}
abbrev Row (m : ℕ) (S : Type) := S × Fin m

def off {i j : Fin m} (h : i ≠ j) : Pair m := ⟨(i,j),h⟩
def col (s : Letter m S) := s.1.val.2
def input (s : S) (i : Fin m) : Row m S := (s,i)

structure Index (m : ℕ) where
  base : Fin m
  pick : Fin m → Fin m
  ne : ∀ i, i ≠ pick i

variable (S : Type) (a : Index m)

def test : Rules (V m) (Pair m) (Base S a.base) (Row m S) (Letter m S ⊕ Letter m S) where
  first := coord a.base
  constant c := .inl (c,none)
  action c := RankTail.transv c.val.1 c.val.2
  stab b := .inl b.val
  root u := .inl (off (a.ne u.2), some u.1)
  row u := coord u.2
  col u := coord (a.pick u.2)

variable {S} (eqs : O → List S × Option (List S))
def coeff : Option S → Presented eqs
  | none => 1
  | some s => monomial eqs [s]

variable {eqs a} {rel : Λ → List (Letter m S ⊕ Letter m S)}
    (L : System m (Presented eqs) (GroupOf rel))

def Named : Prop := ∀ g : Letter m S, gen rel (.inl g) = L.x g.1.val.1 g.1.val.2 (coeff eqs g.2)

theorem shape (named : Named L) (o : Orbit (test S a) rel) (hc : o.col = col) :
    Shape o input L where
  unit i j h := ⟨off h,named (off h,none),rfl⟩
  constants c := ⟨_,_,c.property,named (c,none),rfl⟩
  letters i j h s := ⟨.inl (off h,some s),named (off h,some s),by rw [hc]; rfl⟩
  stabilizers b := by
    rw [hc]
    exact ⟨_,_,b.val.1.property,named b.val⟩
  rows s i := ⟨_,a.ne i,rfl,named (off (a.ne i),some s)⟩

variable (a) (rel)
abbrev mk := PresentedGroup.mk (Prepared.presentation rel)
abbrev W (S : Type) := Stabilizer.word (test S a)
abbrev E (S : Type) := target (test S a)

def parabolic : Subgroup (GroupOf rel) where
  carrier := {x | ∃ l, mk rel (product (subgen (test S a)) l) = x}
  one_mem' := ⟨[],by simp [product,mk]⟩
  mul_mem' := by
    rintro x y ⟨l,rfl⟩ ⟨r,rfl⟩
    exact ⟨l++r,by simp [product]⟩
  inv_mem' := by
    rintro x ⟨l,rfl⟩
    refine ⟨l.reverse.map (Equiv.sumComm _ _),?_⟩
    induction l with
    | nil => simp [product]
    | cons i l ih =>
      simp only [product,List.reverse_cons,List.map_append,List.map_nil,List.map_cons,
        List.prod_cons,List.prod_append,List.prod_nil,mul_one,subgen_flip,map_mul,map_inv,
        mul_inv_rev] at ih ⊢
      rw [ih]

abbrev Point := GroupOf rel ⧸ parabolic a rel
def base : Point a rel := (1 : GroupOf rel)
def pos (w : List (Pair m)) : Point a rel := mk rel (W a S w) • base a rel

theorem related (w v : FreeGroup (Letter m S)) (h : mk rel w • base a rel = mk rel v • base a rel) :
    Related rel (subgen (test S a)) w v := by
  change ((mk rel w * 1 : GroupOf rel) : Point a rel) = ↑(mk rel v * 1) at h
  rw [mul_one,mul_one] at h
  obtain ⟨p,hp⟩ := (QuotientGroup.eq.mp h.symm : (mk rel v)⁻¹ * mk rel w ∈ parabolic a rel)
  refine ⟨p,?_⟩
  rw [map_mul]
  exact (mul_inv_cancel_left _ _).symm.trans (congrArg (mk rel v * ·) hp.symm)

end Improve.Bit.Canonical
