import LeanMipstar.Machine.Poly.Flat
import LeanMipstar.Machine.Poly.ListFold
import LeanMipstar.Diagonal.Exponent
import FiniteModules.Balanced

/-! Polynomial time for functions on finite alphabets, for functions indexed by
a finite type, and for multiplying neighbours in a list. -/
noncomputable section
namespace FiniteModules.Poly
open MIPStar.Machine hiding step
open Balanced

variable {α β γ X : Type} [DEnc α] [DEnc β] [DEnc γ]

/-- Letters of a finite alphabet are encoded by their numbers. -/
def finEnc (X : Type) [Finite X] : DEnc X :=
  letI := Fintype.ofFinite X
  ⟨fun x => toDat (Fintype.equivFin X x).val, fun _ _ h =>
    (Fintype.equivFin X).injective (Fin.ext (DEnc.toDat_injective h))⟩

/-- An encoding along an injection. -/
def viaEnc {X : Type} (f : X → α) (hf : Function.Injective f) : DEnc X :=
  ⟨fun x => toDat (f x), fun _ _ h => hf (DEnc.toDat_injective h)⟩

theorem fixed [Finite X] [DEnc X] (g : X → β) : PolyTime g := by
  classical
  letI := Fintype.ofFinite X
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    suffices ∀ l : Finset X, ∃ u : X → β, PolyTime u ∧ ∀ s ∈ l, u s = g s by
      obtain ⟨u,hu,hw⟩ := this Finset.univ
      exact hu.congr fun s => by rw [hw s (Finset.mem_univ _)]
    intro l
    induction l using Finset.induction_on with
    | empty => exact ⟨fun _ => g x₀,PolyTime.const _,by simp⟩
    | @insert a l _ ih =>
      obtain ⟨u,hu,hw⟩ := ih
      refine ⟨fun x => if x = a then g a else u x,
        PolyTime.ite (PolyTime.id.eq (PolyTime.const a)) (PolyTime.const _) hu,?_⟩
      intro s hs
      dsimp only
      split
      · next h => rw [h]
      · next h => exact hw s ((Finset.mem_insert.mp hs).resolve_left h)
  · exact ⟨.skip,0,fun x => (hX ⟨x⟩).elim⟩

theorem choose [Finite X] [DEnc X] {g : α → X} (hg : PolyTime g) {f : X → α → β}
    (h : ∀ x, PolyTime (f x)) : PolyTime fun t => f (g t) t := by
  classical
  letI := Fintype.ofFinite X
  by_cases hA : Nonempty α
  · obtain ⟨a₀⟩ := hA
    suffices ∀ l : Finset X, ∃ k : α → β, PolyTime k ∧ ∀ t, g t ∈ l → k t = f (g t) t by
      obtain ⟨k,hk,e⟩ := this Finset.univ
      exact hk.congr fun t => by rw [e t (Finset.mem_univ _)]
    intro l
    induction l using Finset.induction_on with
    | empty => exact ⟨f (g a₀),h _,by simp⟩
    | @insert x l _ ih =>
      obtain ⟨k,hk,e⟩ := ih
      refine ⟨fun t => if g t = x then f x t else k t,
        PolyTime.ite (hg.eq (PolyTime.const x)) (h x) hk,fun t ht => ?_⟩
      dsimp only
      split
      · next he => rw [he]
      · next he => exact e t ((Finset.mem_insert.mp ht).resolve_left he)
  · exact ⟨.skip,0,fun x => (hA ⟨x⟩).elim⟩

lemma fin_size [Finite X] [DEnc X] : ∃ c, ∀ x : X, dsize x ≤ c := by
  letI := Fintype.ofFinite X
  exact ⟨Finset.univ.sup dsize,fun x => Finset.le_sup (f := dsize) (Finset.mem_univ x)⟩

/-- Over a finite alphabet, size is linear in length. -/
lemma word_size [Finite X] [DEnc X] : ∃ c, ∀ l : List X, dsize l ≤ c * l.length + 1 := by
  obtain ⟨c,hc⟩ := fin_size (X := X)
  refine ⟨c+1,fun l => ?_⟩
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [dsize_listCons,List.length_cons,Nat.mul_succ]
    have := hc x
    omega

lemma list_size (l : List α) (B : ℕ) (h : ∀ x ∈ l, dsize x ≤ B) :
    dsize l ≤ l.length * (B+1) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    rw [dsize_listCons,List.length_cons,Nat.succ_mul]
    omega

section Triples
/-- Three-entry vectors as triples. -/
instance vecEnc : DEnc (Fin 3 → α) := viaEnc (fun x => (x 0,x 1,x 2)) (by
  intro x y h
  simp only [Prod.mk.injEq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2)

lemma vec_size (x : Fin 3 → α) : dsize x = dsize (x 0,x 1,x 2) := rfl

theorem entry {f : β → Fin 3 → α} (hf : PolyTime f) (i : Fin 3) : PolyTime fun t => f t i := by
  have h : PolyTime fun t => (f t 0,f t 1,f t 2) := hf.congr fun _ => rfl
  fin_cases i
  · exact PolyTime.fst.comp h
  · exact (PolyTime.fst.comp PolyTime.snd).comp h
  · exact (PolyTime.snd.comp PolyTime.snd).comp h

theorem vector {f : β → Fin 3 → α} (h : ∀ i, PolyTime fun t => f t i) : PolyTime f :=
  ((h 0).pair ((h 1).pair (h 2))).congr fun _ => rfl
end Triples

section Pairing
variable {f : α → α → α} {C : ℕ}

lemma step_size (hC : ∀ x y, dsize (f x y) ≤ C*(dsize x+dsize y)) (l : List α) :
    dsize (sweep f l).2 + (C+1)*dsize (sweep f l).1 ≤ (C+3)*(3*(dsize l+1)) := by
  induction l with
  | nil => simp [sweep]; nlinarith
  | cons x l ih =>
    change dsize (step f x (sweep f l)).2 + (C+1)*dsize (step f x (sweep f l)).1 ≤ _
    rw [dsize_listCons]
    rcases h : sweep f l with ⟨_|y,o⟩ <;> rw [h] at ih <;>
      simp only [step,dsize_none,dsize_some,dsize_listCons] at ih ⊢
    · nlinarith [Nat.zero_le (dsize x)]
    · nlinarith [hC x y,Nat.zero_le (dsize x)]

theorem pair_poly (hf : PolyTime₂ f) (hC : ∀ x y, dsize (f x y) ≤ C*(dsize x+dsize y)) :
    PolyTime (pair f) := by
  have hs : PolyTime fun p : List α × (α × (Option α × List α)) => step f p.2.1 p.2.2 := by
    have x : PolyTime fun p : List α × (α × (Option α × List α)) => p.2.1 :=
      PolyTime.fst.comp PolyTime.snd
    have o : PolyTime fun p : List α × (α × (Option α × List α)) => p.2.2.1 :=
      PolyTime.fst.comp (PolyTime.snd.comp PolyTime.snd)
    have l : PolyTime fun p : List α × (α × (Option α × List α)) => p.2.2.2 :=
      PolyTime.snd.comp (PolyTime.snd.comp PolyTime.snd)
    have h₁ : PolyTime fun q : (List α × (α × (Option α × List α))) × α => f q.1.2.1 q.2 :=
      PolyTime₂.comp hf (x.comp PolyTime.fst) PolyTime.snd
    have h₂ : PolyTime fun q : (List α × (α × (Option α × List α))) × α => q.1.2.2.2 :=
      l.comp PolyTime.fst
    have h₃ : PolyTime fun q : (List α × (α × (Option α × List α))) × α =>
        ((none : Option α),f q.1.2.1 q.2 :: q.1.2.2.2) := PolyTime.none.pair (h₁.listCons h₂)
    refine (PolyTime.optionCasesOn o ((PolyTime.some x).pair l) h₃).congr ?_
    rintro ⟨_,x,_|y,o⟩ <;> rfl
  have hw : PolyTime (sweep f) := by
    refine PolyTime.listFoldr (l := fun a : List α => a)
      (init := fun _ => ((none : Option α),([] : List α)))
      (step := fun p => step f p.2.1 p.2.2) PolyTime.id (PolyTime.const _) hs
      ⟨3*(C+3)+3,fun a i hi => ?_⟩
    have e : ((a.reverse.take i).foldl (fun s g => step f g s) (none,[])) =
        sweep f (a.drop (a.length-i)) := by
      rw [sweep,List.take_reverse,List.foldl_reverse]
    rw [e]
    have h₁ := step_size hC (a.drop (a.length-i))
    have mono : dsize (a.drop (a.length-i)) ≤ dsize a := by
      generalize a.length-i = k
      clear hi e h₁
      induction a generalizing k with
      | nil => simp
      | cons x a ih =>
        cases k with
        | zero => simp
        | succ k => rw [List.drop_succ_cons,dsize_listCons]; have := ih k; omega
    rw [show dsize (sweep f (a.drop (a.length-i))) =
      dsize (sweep f (a.drop (a.length-i))).1 + dsize (sweep f (a.drop (a.length-i))).2 + 1
      from dsize_pair _ _]
    have h₂ : dsize a + 1 ≤ (dsize a+1)^(3*(C+3)+3) := Nat.le_self_pow (by omega) _
    nlinarith
  have hl : PolyTime (Option.toList : Option α → List α) := by
    refine (PolyTime.optionCasesOn PolyTime.id (PolyTime.const [])
      (h := fun q : Option α × α => [q.2])
      (PolyTime.listCons PolyTime.snd (PolyTime.const []))).congr ?_
    intro o; cases o <;> rfl
  exact PolyTime.listAppend (hl.comp (PolyTime.fst.comp hw)) (PolyTime.snd.comp hw)
end Pairing

end FiniteModules.Poly
