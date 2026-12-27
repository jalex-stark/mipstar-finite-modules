import FiniteModules.Reduction
import FiniteModules.Spelling

/-! Hard-wire only finite alphabets and fixed tables. The spelling itself is a
primitive recursion on the input word. Recover a total program on arbitrary
lists from the code-indexed interface to handle all suffixes uniformly. -/
noncomputable section
namespace FiniteModules
open Primrec
open Nat.Partrec (Code)

def finiteCoding (S : Type) [Fintype S] : Primcodable S :=
  Primcodable.ofEquiv _ (Fintype.equivFin S)

namespace Printing
variable {T S X Y : Type} [Primcodable X] [Primcodable Y]

theorem lookup [Finite S] (f : S → X) (hf : Function.Injective f) (g : S → Y) (base : Y) :
    ∃ u : X → Y, Primrec u ∧ ∀ s, u (f s) = g s := by
  classical
  suffices ∀ l : Finset S, ∃ u : X → Y, Primrec u ∧ ∀ s ∈ l, u (f s) = g s by
    letI fs := Fintype.ofFinite S
    obtain ⟨u,hu,hw⟩ := this Finset.univ
    exact ⟨u,hu,fun s => hw s (Finset.mem_univ _)⟩
  intro l
  induction l using Finset.induction_on with
  | empty => exact ⟨fun _ => base,const _,by simp⟩
  | @insert a l _ ih =>
    obtain ⟨u,hu,hw⟩ := ih
    refine ⟨fun x => if x = f a then g a else u x,
      Primrec.ite (Primrec.eq.comp .id (const _)) (const _) hu,?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · simp
    · dsimp only
      split
      · next h => rw [hf h]
      · exact hw s hs

theorem fixed [Finite X] (g : X → Y) : Primrec g := by
  obtain ⟨u,hu,hw⟩ := lookup (fun x : X => x) Function.injective_id (fun x => some (g x)) none
  exact Primrec.option_some_iff.mp (hu.of_eq hw)

theorem unnumber [Finite X] (f : X → ℕ) (hf : Function.Injective f) :
    ∃ u : List ℕ → List X, Primrec u ∧ ∀ w : List X, u (w.map f) = w := by
  obtain ⟨u,hu,e⟩ := lookup f hf some none
  refine ⟨fun l => l.filterMap u,listFilterMap .id (.mk (hu.comp snd)),?_⟩
  intro w
  induction w <;> simp [*]

lemma map_fixed [Finite X] (g : X → Y) : Primrec (List.map g) :=
  list_map .id (.mk ((fixed g).comp snd))

theorem numbered [Finite X] {w : Code → List X} (hw : Numbered w) : Computable w := by
  obtain ⟨f,hf,h⟩ := hw
  obtain ⟨u,hu,e⟩ := unnumber f hf
  exact (hu.to_comp.comp h).of_eq (fun c => e _)

theorem encode {w : Code → List X} (hw : Computable w) : Numbered w :=
  ⟨Encodable.encode,Encodable.encode_injective,
    (list_map (g := fun _ : List X => @Encodable.encode X _) .id (.mk (Primrec.encode.comp snd))).to_comp.comp hw⟩

theorem spelling_program {m : ℕ} [Finite Y] (D : Layout m X Y) (h : Printable D)
    (v : Sec4.Characters.V m) : Computable (fun w => D.spell w v) := by
  let decode := fun c : Code => (Encodable.decode (Encodable.encode c) : Option (List X)).getD []
  have hd : Primrec decode := option_getD.comp (Primrec.decode.comp Primrec.encode) (const [])
  obtain ⟨f,hf,hp⟩ := h
  obtain ⟨u,hu,e⟩ := unnumber f hf
  have hs := hu.to_comp.comp (hp decode (encode hd.to_comp) v)
  have hc : Primrec (fun w : List X => Denumerable.ofNat Code (Encodable.encode w)) :=
    (Primrec.ofNat Code).comp Primrec.encode
  refine (hs.comp hc.to_comp).of_eq ?_
  intro w
  simp [e,decode]

end Printing

namespace Spelling
open Blocks Sec4.Characters
open Improve.Bit.Canonical (Index)
variable {m : ℕ} {S F T : Type} [Field F] [Primcodable T]

lemma comm_primrec {I : Type} [Primcodable I] {x y : T → Text I}
    (hx : Primrec x) (hy : Primrec y) : Primrec (fun t => comm (x t) (y t)) :=
  list_append.comp (list_append.comp (list_append.comp hx hy) hx) hy

section
variable [Finite S] [Primcodable S] [Primcodable (H m S F)]

theorem mid_primrec : Primrec (mid (F := F) (m := m) (S := S)) := by
  let g : S → Script m S F := fun s => comm (single (D (some s),1)) (single (B,1))
  let step := fun p : S × Script m S F => comm (g p.1) (comm (single (C,1)) p.2)
  have hs : Primrec step :=
    comm_primrec ((Printing.fixed g).comp fst) (comm_primrec (const _) snd)
  refine (list_foldr (h := fun _ => step) .id (const (single (D none,1)))
    (.mk (hs.comp snd))).of_eq ?_
  intro w
  induction w with
  | nil => rfl
  | cons s w ih => simp only [id_eq,List.foldr_cons] at ih ⊢; rw [ih]; rfl

theorem finish_primrec (i : Fin m) :
    Primrec (finish (F := F) (S := S) i) :=
  comm_primrec (comm_primrec (comm_primrec (const _) mid_primrec) (const _)) (const _)

theorem spell_primrec (v : V m) : Primrec (fun w : List S => spell (F := F) w v) := by
  unfold spell
  generalize List.finRange m = l
  induction l with
  | nil => exact const []
  | cons i l ih =>
    simp only [List.flatMap_cons]
    by_cases hi : v i = 0
    · simp only [if_pos hi,List.nil_append]; exact ih
    · simp only [if_neg hi]; exact list_append.comp (finish_primrec _) ih
end

theorem printable [Fintype S] [Finite F] (a : Index m) {l h : ℕ} (r : Fin h → Script m S F)
    (t : Fin l → List (Symbols m S)) : Printable (layout a r t) := by
  letI : Primcodable S := finiteCoding _
  letI : Fintype (H m S F) := Fintype.ofFinite _
  letI : Primcodable (H m S F) := finiteCoding _
  refine ⟨Encodable.encode,Encodable.encode_injective,fun w hw v => ?_⟩
  exact (Printing.map_fixed Encodable.encode).to_comp.comp
    ((spell_primrec (F := F) v).to_comp.comp (Printing.numbered hw))

end Spelling
end FiniteModules
