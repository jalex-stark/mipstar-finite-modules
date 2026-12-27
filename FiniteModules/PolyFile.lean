import FiniteModules.PolyTable

/-! The complete list of tests for a word is printed in polynomial time as soon
as the sign words are. -/
noncomputable section
namespace FiniteModules.Poly
open MIPStar.Machine hiding step
open Checks Gadget Sec4.Characters Improve.Bit.Canonical

variable {α : Type} [DEnc α] {m : ℕ} {S H X : Type} [Fintype S] [Fintype H]

theorem eq_poly (b : Bool) {x y : α → Checks.Text m S H} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun t => (⟨b,x t,y t⟩ : Rule m S H) := eqn_poly (PolyTime.const b) hx hy

lemma batch_poly [Fintype X] (q : α → X → Rule m S H) (h : ∀ a, PolyTime fun t => q t a) :
    PolyTime fun t => batch (q t) := by
  unfold batch
  generalize (Finset.univ : Finset X).toList = l
  induction l with
  | nil => exact PolyTime.const ([] : List (Rule m S H))
  | cons a l ih => exact PolyTime.listCons (h a) ih

lemma act_poly (g : Term (Alphabet m S H)) {x : α → Checks.Text m S H} (hx : PolyTime x) :
    PolyTime fun t => act g (x t) :=
  PolyTime.listCons (PolyTime.const g) (hx.listAppend (PolyTime.const [Word.invert g]))

lemma tails_eq {T : Type} (l : List T) :
    l.tails = (List.range (l.length+1)).map fun i => l.drop i := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂; simp

variable [DEnc S] [DEnc H] (D : Layout m S H)
  (h : ∀ v, PolyTime fun w : List S => D.spell w v)

include h in
theorem sign_poly (i : V m) : PolyTime fun v => sign D v i := by
  by_cases hi : i = 0
  · simp only [sign,if_pos hi]; exact PolyTime.const _
  · simp only [sign,if_neg hi]
    exact PolyTime.listMap (h i) ((fixed aux).comp PolyTime.snd)

include h in
theorem row_poly' (s : S) (i : Fin m) : PolyTime fun v => Checks.row D v s i := by
  let t := test S D.a
  have hc := sign_poly D h (t.col (s,i))
  have hr := (sign_poly D h (t.row (s,i))).comp (PolyTime.listCons (PolyTime.const s) PolyTime.id)
  exact eq_poly false (act_poly (gen (t.root (s,i))) hc) (hr.listAppend hc)

include h in
theorem adjacent_poly : PolyTime (adjacentRules D) := by
  have hs : PolyTime fun p : List S × S => batch (Checks.row D p.1.tail p.2) :=
    choose PolyTime.snd (f := fun s (p : List S × S) => batch (Checks.row D p.1.tail s)) fun s =>
      (batch_poly (fun v => Checks.row D v s) (row_poly' D h s)).comp PolyTime.fst.listTail
  refine (PolyTime.optionCasesOn PolyTime.id.listHead? (PolyTime.const []) hs).congr fun v => ?_
  cases v <;> rfl

include h in
theorem moving_poly : PolyTime fun v => moving D v := by
  have z := sign_poly D h
  let t := test S D.a
  have a := batch_poly (commute D) (fun p => eq_poly false
    ((z p.1).listAppend (PolyTime.const [aux p.2])) (PolyTime.listCons (PolyTime.const (aux p.2)) (z p.1)))
  have b := batch_poly (square D) (fun i =>
    eq_poly false ((z i).listAppend (z i)) (PolyTime.const []))
  have c := batch_poly (addition D) (fun p =>
    eq_poly false (z (p.1+p.2)) ((z p.1).listAppend (z p.2)))
  have d := batch_poly (Checks.constant D) (fun p =>
    eq_poly false (act_poly (gen (t.constant p.1)) (z p.2)) (z (t.action p.1 p.2)))
  have e := batch_poly (stabilize D) (fun p =>
    eq_poly false (act_poly (gen (t.stab p)) (z t.first)) (z t.first))
  exact ((((a.listAppend b).listAppend c).listAppend d).listAppend e).listAppend (adjacent_poly D h)

include h in
theorem file_poly : PolyTime fun w => file D w := by
  have z := sign_poly D h (test S D.a).first
  have t : PolyTime fun w : List S => w.tails := by
    refine (PolyTime.listMap (l := fun w : List S => List.range (() :: w.map fun _ => ()).length)
      (f := fun p : List S × ℕ => p.1.drop p.2)
      (PolyTime.listRange (PolyTime.listCons (PolyTime.const ())
        (PolyTime.listMap PolyTime.id (PolyTime.const ()))))
      (PolyTime.listDropNat PolyTime.fst PolyTime.snd)).congr fun w => ?_
    rw [tails_eq,List.length_cons,List.length_map]
  exact PolyTime.listCons (eq_poly true (act_poly flip z) z) ((PolyTime.const (Checks.fixed D)).listAppend
    (PolyTime.listFlatMap t ((moving_poly D h).comp PolyTime.snd)))

include h in
theorem reserve_bound : PolyBound (reserve D) := by
  have l : PolyBound fun w : List S => w.length+1 :=
    PolyBound.dsize.mono fun w => length_lt_dsize w
  exact ((l.mul (PolyBound.const _)).add l).add (volume_bound.comp (file_poly D h).sizeBound)

end FiniteModules.Poly
