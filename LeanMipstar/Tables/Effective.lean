import LeanMipstar.Tables.Enumeration
import LeanMipstar.Tables.Build
import LeanMipstar.Game.Schmidt

/-!
# Computing the table of a finite game

Given effective length bounds, sampling maps and acceptance test, writing out the whole game
is computable.
-/

namespace MIPStar.Tables

/-- A four-string input to the Boolean predicate of `def:normal-game`. -/
abbrev Play := List Bool × List Bool × List Bool × List Bool

/-- Tupled version of the decision function of `def:normal-game`. -/
def onPlay (D : List Bool → List Bool → List Bool → List Bool → Bool) (p : Play) : Bool :=
  D p.1 p.2.1 p.2.2.1 p.2.2.2

variable {α : Type} [Primcodable α] {s t : α → ℕ}
  {L R : α → List Bool → List Bool}
  {D : α → List Bool → List Bool → List Bool → List Bool → Bool}

open Computable

private theorem indexOf {f : α → List Bool} {l : α → List (List Bool)}
    (hf : Computable f) (hl : Computable l) :
    Computable fun i => (l i).idxOf (f i) :=
  (Primrec.list_idxOf.to_comp.comp hf hl).of_eq fun i => by
    exact congrArg (fun e => @List.idxOf (List Bool) e (f i) (l i))
      (lawful_beq_subsingleton _ _)

private theorem computable_weights (hs : Computable s) (hl : Computable₂ L)
    (hr : Computable₂ R) :
    Computable fun i => (words (s i)).map (sample (s i) (L i) (R i)) := by
  have hw := primrec_words.to_comp.comp hs
  refine computable_map hw (Computable₂.mk ?_)
  exact (indexOf (hl.comp fst snd) (hw.comp fst)).pair
    ((indexOf (hr.comp fst snd) (hw.comp fst)).pair (const 1))

private theorem computable_row {x y a b : α → List Bool}
    (hs : Computable s) (ht : Computable t) (hx : Computable x) (hy : Computable y)
    (ha : Computable a) (hb : Computable b)
    (hd : Computable fun i => D i (x i) (y i) (a i) (b i)) :
    Computable fun i => row (s i) (t i) (D i) (x i) (y i) (a i) (b i) := by
  have hw := primrec_words.to_comp.comp hs
  have hv := primrec_answers.to_comp.comp ht
  have h := (indexOf hx hw).pair ((indexOf hy hw).pair ((indexOf ha hv).pair (indexOf hb hv)))
  refine (Computable.cond hd (list_cons.comp h (const [])) (const [])).of_eq ?_
  intro i
  unfold row
  cases D i (x i) (y i) (a i) (b i) <;> rfl

/-- All possible plays of the finite game `def:normal-game`. -/
def plays (s t : ℕ) : List Play :=
  (words s).flatMap fun x => (words s).flatMap fun y =>
    (answers t).flatMap fun a => (answers t).map fun b => (x, y, a, b)

/-- Pair two finite enumerations, as in the inputs to `def:normal-game`. -/
theorem primrec_cross {β γ : Type} [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → List γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun i => (f i).flatMap fun b => (g i).map fun c => (b, c) := by
  refine Primrec.list_flatMap hf ?_
  exact (Primrec.list_map (hg.comp Primrec.fst)
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂

theorem primrec_plays : Primrec₂ plays := by
  have h : Primrec fun i : ℕ × ℕ => (words i.1).flatMap fun x =>
      ((words i.1).flatMap fun y => ((answers i.2).flatMap fun a =>
        (answers i.2).map fun b => (a, b)).map fun z => (y, z)).map fun z => (x, z) :=
    primrec_cross (primrec_words.comp Primrec.fst)
    (primrec_cross (primrec_words.comp Primrec.fst)
      (primrec_cross (primrec_answers.comp Primrec.snd) (primrec_answers.comp Primrec.snd)))
  exact h.to₂.of_eq fun s t => by simp [plays, List.map_flatMap, Function.comp_def]

private theorem computable_wins (hs : Computable s) (ht : Computable t)
    (hd : Computable₂ fun i => onPlay (D i)) :
    Computable fun i => (words (s i)).flatMap fun x => (words (s i)).flatMap fun y =>
      (answers (t i)).flatMap fun a => (answers (t i)).flatMap fun b =>
        row (s i) (t i) (D i) x y a b := by
  have hr : Computable₂ fun i (p : Play) =>
      row (s i) (t i) (D i) p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    apply Computable₂.mk
    exact computable_row (α := α × Play) (D := fun p : α × Play => D p.1)
      (hs.comp fst) (ht.comp fst)
      (fst.comp snd) (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd)))
      (snd.comp (snd.comp (snd.comp snd))) hd
  refine (computable_flatMap (primrec_plays.to_comp.comp hs ht) hr).of_eq ?_
  intro i
  simp [plays, List.flatMap_assoc, List.flatMap_map]

/-- The explicit finite table in `thm:halting` is computable from uniform algorithms for the
components of `def:normal-game`, even with varying alphabet sizes. -/
theorem computable_table (hs : Computable s) (ht : Computable t)
    (hl : Computable₂ L) (hr : Computable₂ R) (hd : Computable₂ fun i => onPlay (D i)) :
    Computable fun i => table (s i) (t i) (L i) (R i) (D i) := by
  have hx := list_length.comp (primrec_words.to_comp.comp hs)
  have ha := list_length.comp (primrec_answers.to_comp.comp ht)
  have h := hx.pair (hx.pair (ha.pair (ha.pair
    ((computable_weights hs hl hr).pair (computable_wins hs ht hd)))))
  exact (@Primrec.of_equiv_symm _ _ CGame CGame.equivProd).to_comp.comp h

end MIPStar.Tables
