import FiniteModules.Checklist
import FiniteModules.Lists

/-! Only the finite tables are constants. Each sign word, every
adjacent test and the reserve are computed from the given list. -/
noncomputable section
namespace FiniteModules.Checks
open Computable Gadget Sec4.Characters Improve.Bit.Canonical
variable {m : ℕ} {S H X T : Type} [Fintype S] [Fintype H] [Primcodable T]

theorem eqC (b : Bool) {x y : T → Text m S H} (hx : Computable x) (hy : Computable y) :
    Computable fun t => (⟨b,x t,y t⟩ : Rule m S H) :=
  (Primrec.of_equiv_symm (e:=Packet.eqEquiv _)).to_comp.comp
    ((const b).pair (hx.pair hy))

lemma batchC [Fintype X] (q : T → X → Rule m S H)
    (h : ∀ a, Computable fun t => q t a) :
    Computable (fun t => batch (q t)) := by
  unfold batch
  generalize (Finset.univ : Finset X).toList = l
  induction l with
  | nil => exact const []
  | cons a l ih => exact list_cons.comp (h a) ih

lemma actC (g : Term (Alphabet m S H)) {x : T → Text m S H} (hx : Computable x) :
    Computable fun t => act g (x t) :=
  list_cons.comp (const g) (list_append.comp hx (const [Word.invert g]))

variable [Primcodable S] [Primcodable H] (D : Layout m S H) (h : Printable D)

include h in
theorem signC (i : V m) : Computable fun v => sign D v i := by
  by_cases hi : i = 0
  · simp only [sign,if_pos hi]; exact const _
  · simp only [sign,if_neg hi]
    exact (Printing.map_fixed aux).to_comp.comp (Printing.spelling_program D h i)

include h in
theorem rowC (s : S) (i : Fin m) : Computable fun v => row D v s i := by
  let t := test S D.a
  have hc := signC D h (t.col (s,i))
  have hr := (signC D h (t.row (s,i))).comp (list_cons.comp (const s) .id)
  exact eqC false (actC (gen (t.root (s,i))) hc) (list_append.comp hr hc)

include h in
theorem adjacentC : Computable (adjacentRules D) := by
  let f : Option S → List S → Rules m S H := fun a v =>
    match a with
    | none => []
    | some s => batch (row D v.tail s)
  have hf (a) : Computable (f a) := by
    cases a with
    | none => exact const []
    | some s =>
      exact (batchC (fun v => row D v s) (rowC D h s)).comp Primrec.list_tail.to_comp
  exact (Iterate.byCases (f:=f) Primrec.list_head? hf).of_eq fun v => by cases v <;> rfl

include h in
theorem movingC : Computable fun v => moving D v := by
  have z := signC D h
  let t := test S D.a
  have a := batchC (commute D) (fun p => eqC false
    (list_append.comp (z p.1) (const [aux p.2])) (list_cons.comp (const (aux p.2)) (z p.1)))
  have b := batchC (square D) (fun i =>
    eqC false (list_append.comp (z i) (z i)) (const []))
  have c := batchC (addition D) (fun p =>
    eqC false (z (p.1+p.2)) (list_append.comp (z p.1) (z p.2)))
  have d := batchC (constant D) (fun p =>
    eqC false (actC (gen (t.constant p.1)) (z p.2)) (z (t.action p.1 p.2)))
  have e := batchC (stabilize D) (fun p =>
    eqC false (actC (gen (t.stab p)) (z t.first)) (z t.first))
  exact list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (list_append.comp a b) c) d) e) (adjacentC D h)

include h in
theorem fileC : Computable (fun w => file D w) := by
  have z := signC D h (test S D.a).first
  exact list_cons.comp (eqC true (actC flip z) z) (list_append.comp (const (fixed D))
    ((Iterate.flat [] (movingC D h)).comp Iterate.tails.to_comp))

include h in
theorem reserveC : Computable (reserve D) := by
  have length := Primrec.succ.to_comp.comp (@Computable.list_length S _)
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp length
      (const (Fintype.card (V m)))) length)
    (Packet.volumePR.to_comp.comp (fileC D h))

end FiniteModules.Checks
