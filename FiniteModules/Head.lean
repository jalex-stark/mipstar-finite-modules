import Support.ClockStack

/-! A machine with a partial transition function inspecting the two heads.
Words in this file have the top at the *left*. Reverse once at the interface
to the clock's suffix rewriting system. -/
namespace FiniteModules.Head
open Relation

variable {X Q : Type}

abbrev Delta (X Q : Type) := Q → X → X → Option (Stack.Core X Q)

def state (q : Q) (xs ys : List X) : Stack.Core X Q :=
  ⟨xs.reverse,ys.reverse,q⟩

variable (δ : Delta X Q)
abbrev Edge := {p : Q × X × X // (δ p.1 p.2.1 p.2.2).isSome}

def machine : Stack.Machine X Q (Edge δ) where
  src p := state p.val.1 [p.val.2.1] [p.val.2.2]
  dst p := let d := (δ p.val.1 p.val.2.1 p.val.2.2).get p.property
           state d.q d.x d.y

theorem move {q q' : Q} {x y : X} {a b : List X} (l r : List X)
    (h : δ q x y = some ⟨a,b,q'⟩) :
    Stack.step (machine δ) (state q (x::l) (y::r)) (state q' (a ++ l) (b ++ r)) := by
  have he : (δ q x y).isSome := by simp [h]
  refine ⟨⟨(q,x,y),he⟩, l.reverse, r.reverse, by simp [state, machine, Stack.Core.pref], ?_⟩
  have hg : (δ q x y).get he = ⟨a,b,q'⟩ := by simp [h]
  simp only [machine, Stack.Core.pref, state, List.reverse_append, hg]

lemma split {u v : Stack.Core X Q} (h : Stack.step (machine δ) u v) :
    ∃ (q : Q) (x y : X) (l r : List X) (d : Stack.Core X Q),
      u = state q (x::l) (y::r) ∧ δ q x y = some d ∧
      v = state d.q (d.x ++ l) (d.y ++ r) := by
  obtain ⟨⟨⟨q,x,y⟩,he⟩,l,r,rfl,rfl⟩ := h
  refine ⟨q,x,y,l.reverse,r.reverse,_,?_,(Option.some_get he).symm,?_⟩ <;>
    simp [machine, Stack.Core.pref, state]

lemma state_inj {q q' : Q} {l l' r r' : List X}
    (h : state q l r = state q' l' r') : q = q' ∧ l = l' ∧ r = r' := by
  have hx := congrArg List.reverse (congrArg Stack.Core.x h)
  have hy := congrArg List.reverse (congrArg Stack.Core.y h)
  exact ⟨congrArg Stack.Core.q h, by simpa [state] using hx, by simpa [state] using hy⟩

theorem det : Stack.Det (machine δ) := by
  intro u v w h k
  obtain ⟨q,x,y,l,r,d,rfl,e,rfl⟩ := split δ h
  obtain ⟨q',x',y',l',r',d',h',e',rfl⟩ := split δ k
  obtain ⟨rfl,hl,hr⟩ := state_inj h'
  obtain ⟨rfl,rfl⟩ := List.cons.inj hl
  obtain ⟨rfl,rfl⟩ := List.cons.inj hr
  rw [Option.some.inj (e.symm.trans e')]

theorem terminal {q : Q} {l r : List X} (h : ∀ x y, δ q x y = none) :
    ∀ v, ¬ Stack.step (machine δ) (state q l r) v := by
  intro v hv
  obtain ⟨q',x,y,_,_,_,hu,e,_⟩ := split δ hv
  rw [← (state_inj hu).1, h] at e
  contradiction

section Halting
variable {E : Type} {M : Stack.Machine X Q E} {u v : Stack.Core X Q}

lemma accessible (detM : Stack.Det M) (h : Stack.Halt M u) :
    Acc (fun a b => Stack.step M b a) u := by
  obtain ⟨t,path,stop⟩ := h
  induction path using ReflTransGen.head_induction_on with
  | refl => exact Acc.intro _ (fun w hw => False.elim (stop w hw))
  | head hab _ ih =>
    exact Acc.intro _ (fun w hw => (detM _ _ _ hab hw) ▸ ih)

/-- The positive length of a simulated step is essential for reflection. -/
theorem reflection {C : Type} (render : C → Stack.Core X Q) (next : C → C)
    (halted : C → Prop) (detM : Stack.Det M)
    (live : ∀ c, ¬ halted c → TransGen (Stack.step M) (render c) (render (next c)))
    (c : C) (h : Stack.Halt M (render c)) : ∃ k : ℕ, halted (next^[k] c) := by
  have acc := (accessible detM h).transGen
  have go (u) (hu : Acc (Relation.TransGen (fun a b => Stack.step M b a)) u) :
      ∀ b, render b = u → ∃ k : ℕ, halted (next^[k] b) := by
    induction hu with
    | intro a _ ih =>
      intro b hb
      by_cases hh : halted b
      · exact ⟨0,hh⟩
      · have hstep : TransGen (fun x y => Stack.step M y x) (render (next b)) a := by
          rw [← hb]
          exact (live b hh).swap
        obtain ⟨k,hk⟩ := ih _ hstep (next b) rfl
        exact ⟨k+1,hk⟩
  exact go _ acc c rfl

end Halting

end FiniteModules.Head
