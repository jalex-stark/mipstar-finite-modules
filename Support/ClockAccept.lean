import Support.ClockStack

/-!
Forward recognizer for the saturated finite language. j counts the B,b
track including its start marker, and k counts C,c the same way.
Both tracks reject a second start marker and reject data before it.
-/
namespace Stack
open Letter ClockLang
variable {X Q E : Type} (M : Machine X Q E) (stop : Core X Q) (T : ℕ)

def acc : W X Q → List X → List X → ℕ → ℕ → ℕ → Prop
  | [], _,_,_,_,_ => False
  | l s::w, x,y,i,j,k => acc w (x++[s]) y i j k
  | r s::w, x,y,i,j,k => acc w x (y++[s]) i j k
  | a::w, x,y,i,j,k => acc w x y (i+1) j k
  | B::w, x,y,i,j,k => j = 0 ∧ acc w x y i (j+1) k
  | b::w, x,y,i,j,k => 0 < j ∧ acc w x y i (j+1) k
  | C::w, x,y,i,j,k => k = 0 ∧ acc w x y i j (k+1)
  | c::w, x,y,i,j,k => 0 < k ∧ acc w x y i j (k+1)
  | q s::w, x,y,i,j,k => w = [] ∧ j = i+1 ∧ k = 1 ∧ timed (step M) stop T i ⟨x,y,s⟩
  | h s::w, x,y,i,j,k => w = [] ∧ j = i+1 ∧ 0 < k ∧
      timed (step M) stop T (i + (k-1)) ⟨x,y,s⟩

def language : Set (W X Q) := {w | acc M stop T w [] [] 0 0 0}

lemma ls (u x y : List X) (w : W X Q) (i j k : ℕ) :
    acc M stop T (u.map l ++ w) x y i j k ↔ acc M stop T w (x++u) y i j k := by
  induction u generalizing x with
  | nil => simp
  | cons s u ih => simp [acc,ih]

lemma rs (u x y : List X) (w : W X Q) (i j k : ℕ) :
    acc M stop T (u.map r ++ w) x y i j k ↔ acc M stop T w x (y++u) i j k := by
  induction u generalizing y with
  | nil => simp
  | cons s u ih => simp [acc,ih]

theorem acc_word (d : Core X Q) (x y : List X) (w : W X Q) (i j k : ℕ) :
    acc M stop T (word d ++ w) x y i j k ↔
      k = 0 ∧ w = [] ∧ j = i+1 ∧ timed (step M) stop T i (d.pref x y) := by
  simp [word,List.append_assoc,ls,rs,acc,Core.pref,and_left_comm]

theorem initial_word {d : Core X Q} (hd : d ∈ layer (step M) stop T) :
    input d ∈ language M stop T := by
  have e := acc_word M stop T d [] [] [] 0 1 0
  change acc M stop T (B :: word d) [] [] 0 0 0
  rw [acc]
  exact ⟨rfl,by simpa [Core.pref] using e.mpr ⟨rfl,rfl,rfl,initial _ _ hd⟩⟩

variable (det : Det M) (done : ∀ v, ¬ step M stop v)
include det done in
theorem local_rule (t : Rule X Q E) (w : W X Q) (x y : List X) (i j k : ℕ) :
    acc M stop T ((rel M t).1 ++ w) x y i j k ↔
      ∃ v, (rel M t).2 = some v ∧ acc M stop T (v ++ w) x y i j k := by
  cases t with
  | shift e =>
    have st : step M ((M.src e).pref x y) ((M.dst e).pref x y) := ⟨e,x,y,rfl,rfl⟩
    simp [rel,acc,acc_word,time_unique _ _ det done st T]
    grind
  | pair s =>
    have hc : i+1+(k-1) = i+k ∨ k = 0 := by omega
    simp [rel,acc]
    grind
  | kill s => simp [rel,acc]; omega
  | enter s => simp [rel,acc]; grind
  | _ => simp [rel,swap,acc,and_left_comm]

theorem nonempty (t : Rule X Q E) : (rel M t).1 ≠ [] ∧
    ∀ v, (rel M t).2 = some v → v ≠ [] := by
  cases t <;> simp [rel,swap,word]

include det done in
theorem contexts (t : Rule X Q E) (u w : W X Q) (x y : List X) (i j k : ℕ) :
    acc M stop T (u ++ (rel M t).1 ++ w) x y i j k ↔
      ∃ v, (rel M t).2 = some v ∧ acc M stop T (u ++ v ++ w) x y i j k := by
  induction u generalizing x y i j k with
  | nil => exact local_rule M stop T det done t w x y i j k
  | cons s u ih =>
    simp only [List.append_assoc] at ih
    have hn := nonempty M t
    cases he : (rel M t).2 with
    | none =>
      simp only [he,reduceCtorEq,false_and,exists_false,iff_false] at ih ⊢
      cases s <;> simp [acc,ih,hn.1]
    | some v =>
      simp only [he,Option.some.injEq,exists_eq_left'] at ih ⊢
      cases s <;> simp [acc,ih,hn.1,hn.2 v he]

include det done in
theorem closed : ClockLang.Closed (rel M) (language M stop T) :=
  fun t u w => contexts M stop T det done t u w [] [] 0 0 0

end Stack
