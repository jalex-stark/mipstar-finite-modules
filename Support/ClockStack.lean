import Support.ClockLangConfig
import Support.ClockRun
import Mathlib.Tactic.DeriveFintype

/-!
A concrete finite presentation for a deterministic two-stack suffix
machine. The left counter needs no start marker: only a positive excess
on the left is used in the finite-image contradiction.
-/
namespace Stack
variable {X Q E : Type}

structure Core (X Q : Type) where
  x : List X
  y : List X
  q : Q

structure Machine (X Q E : Type) where
  src : E → Core X Q
  dst : E → Core X Q

def Core.pref (d : Core X Q) (x y : List X) : Core X Q := ⟨x ++ d.x,y ++ d.y,d.q⟩

variable (M : Machine X Q E)
def step (u v : Core X Q) := ∃ e x y, u = (M.src e).pref x y ∧ v = (M.dst e).pref x y

def Det := ∀ u v w, step M u v → step M u w → v = w
def Halt (u : Core X Q) := ∃ t, Relation.ReflTransGen (step M) u t ∧ ∀ v, ¬ step M t v

theorem back [Finite E] (v : Core X Q) : {u | step M u v}.Finite := by
  let pred (e : E) := (M.src e).pref (v.x.take (v.x.length - (M.dst e).x.length))
    (v.y.take (v.y.length - (M.dst e).y.length))
  refine (Set.finite_range pred).subset ?_
  rintro u ⟨e,x,y,rfl,rfl⟩
  exact ⟨e,by simp [pred,Core.pref]⟩

inductive Letter (X Q : Type)
  | l : X → Letter X Q
  | r : X → Letter X Q
  | a | b | B | c | C
  | q : Q → Letter X Q
  | h : Q → Letter X Q
  deriving Fintype

open Letter
inductive Rule (X Q E : Type)
  | shift : E → Rule X Q E
  | enter : Q → Rule X Q E
  | pair : Q → Rule X Q E
  | kill : Q → Rule X Q E
  | lr : X → X → Rule X Q E
  | al : X → Rule X Q E
  | ar : X → Rule X Q E
  | bl : X → Rule X Q E
  | br : X → Rule X Q E
  | Bl : X → Rule X Q E
  | Br : X → Rule X Q E
  | aC | bC | BC | ab | aB | ac | bc | Bc
  deriving Fintype

abbrev W (X Q : Type) := List (Letter X Q)
def word (d : Core X Q) : W X Q := d.x.map l ++ d.y.map r ++ [C,q d.q]
def input (d : Core X Q) : W X Q := B :: word d
theorem length (d : Core X Q) : (input d).length = d.x.length + d.y.length + 3 := by
  simp [input,word,Nat.add_assoc]
def swap (i j : Letter X Q) : W X Q × Option (W X Q) := ([i,j],some [j,i])
def rel : Rule X Q E → W X Q × Option (W X Q)
  | .shift e => (word (M.src e),some (a :: b :: word (M.dst e)))
  | .enter s => ([C,q s],some [C,h s])
  | .pair s => ([a,b,h s],some [c,h s])
  | .kill s => ([a,B,h s],none)
  | .lr x y => swap (l x) (r y)
  | .al x => swap a (l x)
  | .ar x => swap a (r x)
  | .bl x => swap b (l x)
  | .br x => swap b (r x)
  | .Bl x => swap B (l x)
  | .Br x => swap B (r x)
  | .aC => swap a C
  | .bC => swap b C
  | .BC => swap B C
  | .ab => swap a b
  | .aB => swap a B
  | .ac => swap a c
  | .bc => swap b c
  | .Bc => swap B c

end Stack
