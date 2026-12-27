import FiniteModules.Format
import FiniteModules.Template

/-! Print the last sign and all multiplication steps of a signed word.
Numbers are assigned directly to the original finite labels, the suffix
variables and the two kinds of binary equation. -/
noncomputable section
namespace FiniteModules.Packet
open Wire Gadget Addresses

variable {L : Type} [Fintype L]

def stepId (e i : ℕ) := Encodable.encode (e,i)
def oldId (x : L) := Encodable.encode (Sum.inl (Fintype.equivFin L x).val : ℕ ⊕ ℕ × ℕ)
def auxId (e i : ℕ) := Encodable.encode (Sum.inr (e,i) : ℕ ⊕ ℕ × ℕ)

def oldArg (x : Term L) := value oldId (name x)
def nextKind (i n : ℕ) : Wire.Kind := if i < n then .direct else .unit
def nextArg (e i n : ℕ) := if i < n then auxId e i + 1 else 0

def last (e : ℕ) (x : Eqn L) :=
  let n := (letters x).length
  Template.table (x.neg,.unit,.unit,nextKind 0 n) (stepId e 0,0,0,nextArg e 0 n)

def mul (e : ℕ) (x : Eqn L) (i : ℕ) :=
  let t := (letters x).getD i Term.id
  let n := (letters x).length
  Template.table (false,kind t,nextKind (i+1) n,nextKind i n)
    (stepId e (i+1),oldArg t,nextArg e (i+1) n,nextArg e i n)

def emit (e : ℕ) (x : Eqn L) :=
  last e x ++ (List.range (letters x).length).flatMap (mul e x)

def bans (l : File L) := (List.range (full l).length).flatMap fun e =>
  emit e ((full l).getD e blank)

section Program
open Primrec
local instance : Primcodable Wire.Kind := finiteCoding _
variable {T : Type} [Primcodable T] {e i n : T → ℕ} {x : T → Eqn L}

theorem instantiate {s : T → Shape} {u : T → Args} (hs : Primrec s) (hu : Primrec u) :
    Primrec fun t => Template.table (s t) (u t) :=
  Template.choosePR (f:=fun r t => Template.table r (u t)) hs
    (fun r => (Template.tablePR r).comp hu)

lemma stepPR (he : Primrec e) (hi : Primrec i) :
    Primrec (fun t => stepId (e t) (i t)) := Primrec.encode.comp (he.pair hi)

lemma nextPR (hi : Primrec i) (hn : Primrec n) :
    Primrec (fun t => nextKind (i t) (n t)) :=
  Primrec.ite (nat_lt.comp hi hn) (const Wire.Kind.direct) (const Wire.Kind.unit)

lemma argPR (he : Primrec e) (hi : Primrec i) (hn : Primrec n) :
    Primrec (fun t => nextArg (e t) (i t) (n t)) := by
  have ha : Primrec fun t => auxId (e t) (i t) :=
    Primrec.encode.comp ((@sumInr ℕ (ℕ × ℕ) _ _).comp (he.pair hi))
  exact Primrec.ite (nat_lt.comp hi hn) (succ.comp ha) (const 0)

lemma lastPR (he : Primrec e) (hx : Primrec x) :
    Primrec fun t => last (e t) (x t) := by
  have hn := list_length.comp (lettersPR.comp hx)
  exact instantiate ((negPR.comp hx).pair ((const _).pair ((const _).pair (nextPR (const 0) hn))))
    ((stepPR he (const 0)).pair ((const 0).pair ((const 0).pair (argPR he (const 0) hn))))

lemma mulPR (he : Primrec e) (hx : Primrec x) (hi : Primrec i) :
    Primrec fun t => mul (e t) (x t) (i t) := by
  have hn := list_length.comp (lettersPR.comp hx)
  have ht := (list_getD Term.id).comp (lettersPR.comp hx) hi
  have hj := succ.comp hi
  exact instantiate ((const false).pair (((Printing.fixed kind).comp ht).pair
    ((nextPR hj hn).pair (nextPR hi hn))))
    ((stepPR he hj).pair (((Printing.fixed oldArg).comp ht).pair
      ((argPR he hj hn).pair (argPR he hi hn))))

lemma emitPR (he : Primrec e) (hx : Primrec x) : Primrec fun t => emit (e t) (x t) :=
  list_append.comp (lastPR he hx) (list_flatMap (g:=fun t => mul (e t) (x t))
    (list_range.comp (list_length.comp (lettersPR.comp hx)))
    (.mk (mulPR (he.comp fst) (hx.comp fst) snd)))

theorem bansPR : Primrec (@bans L _) :=
  list_flatMap (g:=fun l e => emit e ((full l).getD e blank))
    (list_range.comp (list_length.comp fullPR))
    (.mk (emitPR snd ((list_getD blank).comp (fullPR.comp fst) snd)))

end Program

end FiniteModules.Packet
