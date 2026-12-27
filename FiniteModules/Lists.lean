import FiniteModules.Printing

/-! Computable list iteration with a total computable body and a
primitive recursive list of suffixes, including the empty suffix. -/
namespace FiniteModules.Iterate
open Computable
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

theorem tails : Primrec (@List.tails X) := by
  have h : Primrec₂ (fun (_ : List X) (p : X × List X × List (List X)) =>
      (p.1::p.2.1)::p.2.2) :=
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  apply (Primrec.list_rec .id (Primrec.const [[]]) h).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.tails_cons,← ih]
    rfl

theorem flat (base : X) {f : X → List Y} (hf : Computable f) :
    Computable (fun l : List X => l.flatMap f) := by
  let step := fun (l : List X) (p : ℕ × List Y) => p.2 ++ f (l.getD p.1 base)
  have h : Computable₂ step :=
    (list_append.comp (snd.comp snd)
      (hf.comp ((Primrec.list_getD base).to_comp.comp fst (fst.comp snd)))).to₂
  apply (nat_rec list_length (const []) h).of_eq
  intro l
  have hr : (List.range l.length).map (fun i => l.getD i base) = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem?_eq_getElem hj]
  conv_rhs => rhs; rw [← hr]
  rw [List.flatMap_map]
  generalize l.length = n
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,step] at *
    rw [← ih]

theorem byCases [Fintype X] {g : Z → X} (hg : Primrec g)
    {f : X → Z → List Y} (h : ∀ x, Computable (f x)) :
    Computable fun z => f (g z) z := by
  classical
  suffices ∀ l : Finset X, ∃ u : Z → List Y, Computable u ∧
      ∀ z, g z ∈ l → u z = f (g z) z by
    obtain ⟨u,hu,e⟩ := this Finset.univ
    exact hu.of_eq (fun z => e z (Finset.mem_univ _))
  intro l
  induction l using Finset.induction_on with
  | empty => exact ⟨fun _ => [],const _,by simp⟩
  | @insert x l _ ih =>
    obtain ⟨u,hu,e⟩ := ih
    have c := (Primrec.eq.comp hg (Primrec.const x)).decide.to_comp
    refine ⟨_, Computable.cond c (h x) hu, fun z hz => ?_⟩
    by_cases he : g z = x
    · simp [he]
    · simp [he,e z ((Finset.mem_insert.mp hz).resolve_left he)]

end FiniteModules.Iterate
