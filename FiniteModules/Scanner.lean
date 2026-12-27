import FiniteModules.Head
import LeanMipstar.Machine.Basic

/-! One pass out and back per flat instruction. A cell stores a register tag
and either a bit or the end-of-register mark. The scratch bottom has no tag. -/
namespace FiniteModules.Scanner

open Relation MIPStar.Machine Head

def port : Instr → ℕ
  | .push r _ | .pop r | .branch r _ _ _ => r
  | .halt => 0

variable (P : Flat)

def count := P.toFinset.sup port + 1
abbrev Reg := Fin (count P)
abbrev Cell := Reg P × Option Bool
abbrev PC := Fin (P.length + 1)
abbrev Control := PC P ⊕ PC P

def address (p : ℕ) : PC P := ⟨min p P.length, by omega⟩
def fetch (p : PC P) := P[p.val]?.getD .halt

lemma fetch_address (p : ℕ) : fetch P (address P p) = P[p]?.getD .halt := by
  by_cases h : p ≤ P.length
  · simp [fetch, address, min_eq_left h]
  · simp [fetch, address, min_eq_right (le_of_not_ge h),
      List.getElem?_eq_none (le_of_not_ge h)]

def destination (p : PC P) (op : Instr) (b : Option Bool) : PC P :=
  address P (match op with
    | .branch _ l f t => match b with
      | none => l
      | some false => f
      | some true => t
    | _ => p.val + 1)

def edit (op : Instr) (x : Cell P) : List (Cell P) :=
  match op with
  | .push _ b => [(x.1, some b), x]
  | .pop _ => if x.2.isSome then [] else [x]
  | _ => [x]

def delta : Delta (Option (Cell P)) (Control P)
  | .inl p, some x, y =>
    let op := fetch P p
    if op = .halt then none
    else if x.1.val = port op then
      some ⟨(edit P op x).map some, [y], .inr (destination P p op x.2)⟩
    else some ⟨[], [some x, y], .inl p⟩
  | .inl _, none, _ => none
  | .inr p, x, some y => some ⟨[some y,x], [], .inr p⟩
  | .inr p, x, none => some ⟨[x], [none], .inl p⟩

abbrev Step := Stack.step (machine (delta P))

def config (q : Control P) (l r : List (Cell P)) :=
  state q (l.map some) (r.map some ++ [none])

lemma nonempty_scratch (r : List (Cell P)) :
    ∃ y s, r.map some ++ [none] = y :: s := by
  cases r <;> simp

lemma restore (p : PC P) (l r : List (Cell P)) (h : l ≠ []) :
    ReflTransGen (Step P) (config P (.inr p) l r)
      (config P (.inl p) (r.reverse ++ l) []) := by
  induction r generalizing l with
  | nil =>
    obtain _ | ⟨x,l⟩ := l
    · contradiction
    simpa [config] using
      (ReflTransGen.single (move (delta P) (q := .inr p) (x := some x) (y := none)
        (a := [some x]) (b := [none]) (q' := .inl p) (l.map some) [] rfl))
  | cons y r ih =>
    obtain _ | ⟨x,l⟩ := l
    · contradiction
    have step : Step P (config P (.inr p) (x::l) (y::r))
        (config P (.inr p) (y::x::l) r) :=
      by simpa [config] using move (delta P) (q := .inr p) (q' := .inr p) (a := [some y,some x]) (b := []) (x := some x) (y := some y)
           (l.map some) (r.map some ++ [none]) rfl
    simpa [List.append_assoc] using (ih (y::x::l) (by simp)).head step

lemma travel (p : PC P) (op : Instr) (hf : fetch P p = op) (ha : op ≠ .halt)
    (w l r : List (Cell P)) (hw : ∀ x ∈ w, x.1.val ≠ port op) :
    ReflTransGen (Step P) (config P (.inl p) (w ++ l) r)
      (config P (.inl p) l (w.reverse ++ r)) := by
  induction w generalizing r with
  | nil => exact .refl
  | cons x w ih =>
    have step : Step P (config P (.inl p) (x::(w ++ l)) r)
        (config P (.inl p) (w ++ l) (x::r)) := by
      obtain ⟨y,s,hy⟩ := nonempty_scratch P r
      simp only [config, List.map_cons, List.cons_append, hy]
      exact move (delta P) (x := some x) (y := y) (a := []) (b := [some x,y])
        ((w ++ l).map some) s (by simp [delta, hf, ha, hw x (by simp)])
    simpa [List.append_assoc] using
      (ih (x::r) (fun z hz => hw z (by simp [hz]))).head step

/-- Run one nonterminal instruction. All untouched cells are restored.
There is at least one transition even if the register and control remain unchanged. -/
lemma execute (p : PC P) (op : Instr) (hf : fetch P p = op) (ha : op ≠ .halt)
    (w : List (Cell P)) (x : Cell P) (l : List (Cell P))
    (hw : ∀ z ∈ w, z.1.val ≠ port op) (hx : x.1.val = port op)
    (hn : edit P op x ++ l ≠ []) :
    TransGen (Step P) (config P (.inl p) (w ++ (x::l)) [])
      (config P (.inl (destination P p op x.2)) (w ++ (edit P op x ++ l)) []) := by
  have step : Step P (config P (.inl p) (x::l) w.reverse)
      (config P (.inr (destination P p op x.2)) (edit P op x ++ l) w.reverse) := by
    obtain ⟨y,s,hy⟩ := nonempty_scratch P w.reverse
    simp only [config, List.map_cons, List.map_append, hy]
    exact move (delta P) (x := some x) (y := y) (a := (edit P op x).map some) (b := [y])
      (l.map some) s (by simp [delta, hf, ha, hx])
  have pre := travel P p op hf ha w (x::l) [] hw
  rw [List.append_nil] at pre
  have post := restore P (destination P p op x.2) (edit P op x ++ l) w.reverse hn
  rw [List.reverse_reverse] at post
  exact TransGen.trans_left (TransGen.tail' pre step) post

end FiniteModules.Scanner
