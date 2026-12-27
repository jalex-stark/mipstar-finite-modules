import FiniteModules.Addresses
import FiniteModules.Comparison

/-! Precompute the failures in each finite template and specialize them
using only four integers. The theorem lists stays valid when two or
more ports map to the same question. -/
noncomputable section
namespace FiniteModules.Template
open Wire Gadget Addresses Forbidden
open scoped Classical

def labels : Joint.A ≃ Fin 8 := Fintype.equivFinOfCardEq (by
  simp [Joint.A,Site])

abbrev Record (s : Shape) := (test s).Loc × (test s).Loc × Joint.A × Joint.A

def rejects (s : Shape) (p : Record s) :=
  ∃ t, fails ((test s).lhs t) ((test s).rhs t) p.1 p.2.1 p.2.2.1 p.2.2.2

def fixed (s : Shape) := (Finset.univ.filter (rejects s)).toList
theorem in_fixed (s : Shape) (p : Record s) (t : (test s).Ticket)
    (h : fails ((test s).lhs t) ((test s).rhs t) p.1 p.2.1 p.2.2.1 p.2.2.2) :
    p ∈ fixed s := by
  simp only [fixed,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨t,h⟩

def print (s : Shape) (u : Args) (p : Record s) : Play :=
  (code s u p.1,code s u p.2.1,(labels p.2.2.1).val,(labels p.2.2.2).val)
def table (s : Shape) (u : Args) := (fixed s).map (print s u)

theorem tablePR (s : Shape) : Primrec (table s) := by
  unfold table
  generalize fixed s = l
  induction l with
  | nil => exact Primrec.const _
  | cons p l ih =>
    exact Primrec.list_cons.comp ((codePR s p.1).pair ((codePR s p.2.1).pair
      (Primrec.const _))) ih

theorem choosePR {X T Y : Type} [Finite X] [Primcodable X] [Primcodable T] [Primcodable Y]
    {g : T → X} (hg : Primrec g) {f : X → T → List Y} (h : ∀ x, Primrec (f x)) :
    Primrec (fun t => f (g t) t) := by
  letI : Fintype X := Fintype.ofFinite _
  suffices ∀ l : Finset X, ∃ k : T → List Y, Primrec k ∧ ∀ t, g t ∈ l → k t = f (g t) t by
    obtain ⟨k,hk,e⟩ := this Finset.univ
    exact hk.of_eq (fun t => e t (Finset.mem_univ _))
  intro l
  induction l using Finset.induction_on with
  | empty => exact ⟨fun _ => [],Primrec.const _,by simp⟩
  | @insert x l _ ih =>
    obtain ⟨k,hk,e⟩ := ih
    refine ⟨fun t => if g t = x then f x t else k t,
      Primrec.ite (Primrec.eq.comp hg (.const x)) (h x) hk,fun t ht => ?_⟩
    dsimp only
    split
    · next he => rw [he]
    · next he => exact e t ((Finset.mem_insert.mp ht).resolve_left he)

variable {E L : Type} (q : E → Equation L) (idx : E → ℕ) (f : L → ℕ)

def row (e : E) := table (shape (q e)) (args (idx e) f (q e))

theorem fails_map {P Q : Type} (k : P → Q) (x y : Pin P) (q r : Q) (a b : Joint.A) :
    fails (send k x) (send k y) q r a b ↔
      ∃ i j, k i = q ∧ k j = r ∧ fails x y i j a b := by
  constructor
  · rintro (⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩)
    · exact ⟨x.1,x.1,rfl,rfl,.inl ⟨rfl,rfl,h⟩⟩
    · exact ⟨y.1,y.1,rfl,rfl,.inr (.inl ⟨rfl,rfl,h⟩)⟩
    · exact ⟨x.1,y.1,rfl,rfl,.inr (.inr ⟨rfl,rfl,h⟩)⟩
  · rintro ⟨i,j,rfl,rfl,⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩⟩
    · exact .inl ⟨rfl,rfl,h⟩
    · exact .inr (.inl ⟨rfl,rfl,h⟩)
    · exact .inr (.inr ⟨rfl,rfl,h⟩)

theorem lists [Fintype E] (w : Law E) (v : List Play)
    (hv : ∀ z, z ∈ v ↔ ∃ e, z ∈ row q idx f e) :
    Comparison.Lists (game q w) (number q idx f) labels v := by
  intro z
  rw [hv]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨⟨i,j,a,b⟩,hp,rfl⟩ := List.mem_map.mp h
    rw [fixed,Finset.mem_toList,Finset.mem_filter] at hp
    obtain ⟨_,t,ht⟩ := hp
    refine ⟨wire q e i,wire q e j,a,b,?_,⟨e,t⟩,?_⟩
    · exact Prod.ext (apply_wire q idx f e i) (Prod.ext (apply_wire q idx f e j) rfl)
    · exact (fails_map (wire q e) _ _ _ _ _ _).mpr ⟨i,j,rfl,rfl,ht⟩
  · rintro ⟨l,r,a,b,rfl,⟨e,t⟩,h⟩
    obtain ⟨i,j,rfl,rfl,hij⟩ := (fails_map (wire q e) ((patch q e).lhs t)
      ((patch q e).rhs t) _ _ _ _).mp h
    refine ⟨e,List.mem_map.mpr ⟨(i,j,a,b),?_,?_⟩⟩
    · exact in_fixed (shape (q e)) (i,j,a,b) t hij
    · exact Prod.ext (apply_wire q idx f e i) (Prod.ext (apply_wire q idx f e j) rfl)

end FiniteModules.Template
