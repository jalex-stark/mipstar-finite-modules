import Support.ClockLang
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Range

/-! A deterministic machine can have nonunique predecessors. At each
depth the set of predecessors of a fixed stop is finite. A nonnegative
clock bounds the relevant depth when taking the undirected closure. -/
namespace ClockLang
open Relation
variable {C : Type} (step : C → C → Prop) (stop : C)

/-- Configurations with the given number of steps remaining. -/
def layer : ℕ → Set C
  | 0 => {stop}
  | k+1 => {x | ∃ y, step x y ∧ y ∈ layer k}

theorem layer_finite (back : ∀ y, {x | step x y}.Finite) (k : ℕ) :
    (layer step stop k).Finite := by
  induction k with
  | zero => exact Set.finite_singleton _
  | succ k ih =>
    refine (ih.biUnion fun y _ => back y).subset ?_
    rintro x ⟨y,xy,hy⟩
    exact Set.mem_biUnion hy xy

theorem reaches {x : C} (run : ReflTransGen step x stop) :
    ∃ T, x ∈ layer step stop T := by
  induction run using ReflTransGen.head_induction_on with
  | refl => exact ⟨0,rfl⟩
  | head xy _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,_,xy,hk⟩

def timed (T i : ℕ) (x : C) : Prop := ∃ k, i + k = T ∧ x ∈ layer step stop k

theorem time_le {T i : ℕ} {x : C} (h : timed step stop T i x) : i ≤ T := by
  obtain ⟨k,hk,_⟩ := h
  omega

theorem initial {x : C} {T : ℕ} (h : x ∈ layer step stop T) :
    timed step stop T 0 x := ⟨T,Nat.zero_add _,h⟩

theorem time_unique (det : ∀ x y z, step x y → step x z → y = z)
    (done : ∀ y, ¬ step stop y) {x y : C} (xy : step x y) (T i : ℕ) :
    timed step stop T i x ↔ timed step stop T (i+1) y := by
  constructor
  · rintro ⟨k,hk,hx⟩
    cases k with
    | zero =>
      have he : x = stop := hx
      exact (done y (he ▸ xy)).elim
    | succ k =>
      obtain ⟨z,xz,hz⟩ := hx
      exact ⟨k,by omega,(det x y z xy xz).symm ▸ hz⟩
  · rintro ⟨k,hk,hy⟩
    exact ⟨k+1,by omega,y,xy,hy⟩

def ordinary (T : ℕ) : Set (C × ℕ) := {p | timed step stop T p.2 p.1}

theorem ordinary_finite (back : ∀ y, {x | step x y}.Finite) (T : ℕ) :
    (ordinary step stop T).Finite := by
  have hs := (Set.finite_Iic T).biUnion fun k _ =>
    (layer_finite step stop back k).image (fun x => (x,T-k))
  refine hs.subset ?_
  rintro ⟨x,i⟩ ⟨k,hk,hx⟩
  change i + k = T at hk
  exact Set.mem_biUnion (Set.mem_Iic.mpr (show k ≤ T by omega))
    ⟨x,hx,Prod.ext rfl (show T-k=i by omega)⟩

inductive TimeEdge : C × ℕ → C × ℕ → Prop
  | move {x y i} : step x y → TimeEdge (x,i) (y,i+1)

theorem closure (det : ∀ x y z, step x y → step x z → y = z)
    (done : ∀ y, ¬ step stop y) {x : C} {T : ℕ} (h : x ∈ layer step stop T)
    {p : C × ℕ} (path : EqvGen (TimeEdge step) (x,0) p) :
    p ∈ ordinary step stop T := by
  have stable {a b} (e : EqvGen (TimeEdge step) a b) :
      a ∈ ordinary step stop T ↔ b ∈ ordinary step stop T := by
    induction e with
    | rel _ _ e =>
      cases e with
      | move xy => exact time_unique step stop det done xy T _
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (stable path).mp (initial step stop h)

end ClockLang
