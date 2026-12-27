import LeanMipstar.Tables.Alphabet

/-!
# Effective enumeration for `def:normal-game`

The alphabets are primitive recursive in the length bounds. For the actual sampler and
decider, ordinary computability suffices. We give a list traversal theorem at this generality.
-/

namespace MIPStar.Tables

open Primrec in
/-- The question and seed alphabet in `def:normal-game` is primitive recursive. -/
theorem primrec_words : Primrec words := by
  let step (_ : ℕ) (ws : List (List Bool)) :=
    ws.map (false :: ·) ++ ws.map (true :: ·)
  have hs : Primrec₂ step := by
    exact (list_append.comp
      (list_map snd (list_cons.comp (const false) snd).to₂)
      (list_map snd (list_cons.comp (const true) snd).to₂)).to₂
  refine (nat_rec₁ [[]] hs).of_eq ?_
  intro s
  induction s with
  | zero => rfl
  | succ s ih => simp only [ih, step, words]

open Primrec in
/-- The variable-length answer alphabet in `def:normal-game` is primitive recursive. -/
theorem primrec_answers : Primrec answers := by
  let step (t : ℕ) (ws : List (List Bool)) := ws ++ words (t + 1)
  have hs : Primrec₂ step :=
    (list_append.comp snd (primrec_words.comp (succ.comp fst))).to₂
  refine (nat_rec₁ [[]] hs).of_eq ?_
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [ih, step, answers]

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

open Computable in
/-- Evaluate a computable function on a varying finite list, concatenating the outputs.
Used for the winning tuples in `def:normal-game`. -/
theorem computable_flatMap [Inhabited β] {f : α → List β} {g : α → β → List γ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun x => (f x).flatMap (g x) := by
  let step (x : α) (p : ℕ × List γ) := p.2 ++ g x ((f x).getD p.1 default)
  have hs : Computable₂ step :=
    (list_append.comp (snd.comp snd)
      (hg.comp fst ((Primrec.list_getD default).to_comp.comp (hf.comp fst) (fst.comp snd)))).to₂
  refine (nat_rec (list_length.comp hf) (const []) hs).of_eq ?_
  intro x
  have aux (n : ℕ) (hn : n ≤ (f x).length) :
      Nat.rec (motive := fun _ => List γ) [] (fun i ys => step x (i, ys)) n =
        ((f x).take n).flatMap (g x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : n < (f x).length := hn
      rw [List.take_succ_eq_append_getElem h, List.flatMap_append]
      simpa [step, List.getD, List.getElem?_eq_getElem h] using ih h.le
  simpa only [List.take_length] using aux (f x).length le_rfl

open Computable in
/-- Computably evaluate the sampler on every seed from `def:sampler-sample`. -/
theorem computable_map [Inhabited β] {f : α → List β} {g : α → β → γ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun x => (f x).map (g x) := by
  have hs : Computable₂ fun x y => [g x y] :=
    (list_cons.comp (Computable₂.comp hg fst snd) (const [])).to₂
  refine (computable_flatMap hf hs).of_eq ?_
  intro x
  induction f x <;> simp [*]

end MIPStar.Tables
