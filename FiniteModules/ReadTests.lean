import FiniteModules.Checklist

/-! Identify the squared residual of each printed equation with its
matrix counterpart. The adjacent test is indexed by the shorter suffix. -/
noncomputable section
namespace FiniteModules.Checks
open Sec7 Sec7.BinTransport Sec7.TestBridge Sec4.Characters Improve.Bit.Canonical Gadget
variable {m : ℕ} {S H N : Type} [Fintype N] [DecidableEq N]
    (T : Trial m S H N) (D : Layout m S H) (w : List S)
local notation "Q" => Tr.Q (matrixTrace N)
local notation "E" => Packet.error (assignment T)

lemma eqn_error (x y : Text m S H) :
    E (eqn x y) = Q (eval T x - eval T y) := rfl

variable (h : T.Unitary)
include h

lemma read_aux (i : Fin D.hCount) :
    E (auxRel D i) = Q (T.W (Cells.raw (D.aux i)) - 1) := by
  rw [auxRel,eqn_error,eval_h T h,raw,empty]

lemma read_norm (s : Symbols m S) (i : H ⊕ H) :
    E (normRel D (s,i)) =
    Q (star (letters T.u s) * T.U i * letters T.u s - word T.U (D.conjugate s i)) := by
  rw [normRel,eqn_error,eval_h T h]
  simp only [eval,Word.eval,invert,eval_gen,eval_aux T h,mul_one,mul_assoc]

omit h in
lemma read_amb (i : Fin D.lCount) :
    E (ambRel D i) = Q (word (letters T.u) (D.ambient i) - 1) := by
  rw [ambRel,eqn_error,eval_l,empty]

lemma read_commute (p : Pos w) (i : V m) (a : H ⊕ H) :
    E (commute D p.val (i,a)) = Q (bracket (T.Z D w (p,i)) (T.U a)) := by
  rw [commute,eqn_error,join,single,eval_aux T h,eval_sign T h D w p]
  change Q (_ - (aux a).eval 1 (assignment T) * eval T (sign D p.val i)) = _
  rw [eval_aux T h,eval_sign T h D w p,bracket]

lemma read_square (p : Pos w) (i : V m) :
    E (square D p.val i) = Q (T.Z D w (p,i) * T.Z D w (p,i) - 1) := by
  rw [square,eqn_error,join,eval_sign T h D w p,empty]

lemma read_anti :
    E (anti D w) =
      let z := T.Z D w (indexOf w w,(table D.a w).first)
      Q (T.J * z * star T.J + z) := by
  let p : Pos w := ⟨w,List.suffix_refl _⟩
  let z := sign D p.val (test S D.a).first
  change Q (eval T (act flip z) - - eval T z) = _
  rw [sub_neg_eq_add,eval_act]
  unfold z
  rw [eval_sign T h D w p,indexOf_eq w w (List.suffix_refl _)]
  rfl

omit h in
def tupleError (j : Kind D.a S) (x : Tuple.Instances (Pos w) (Occ w) j) :=
  Q (matrix (T.Z D w) (letters T.u) (Tuple.lhs (table D.a w) j) x -
    matrix (T.Z D w) (letters T.u) (Tuple.rhs (table D.a w) j) x)

lemma read_add (p : Pos w) (a : V m × V m) :
    E (addition D p.val a) = tupleError T D w (.inl a) p := by
  rw [addition,eqn_error,join]
  simp only [eval_sign T h D w p]
  rfl

lemma read_constant (p : Pos w) (a : Pair m × V m) :
    E (constant D p.val a) = tupleError T D w (.inr (.inl a)) p := by
  simp only [constant,eqn_error,eval_act,eval_gen,eval_sign T h D w p]
  rfl

lemma read_stab (p : Pos w) (a : Base S D.a.base) :
    E (stabilize D p.val a) = tupleError T D w (.inr (.inr (.inl a))) p := by
  simp only [stabilize,eqn_error,eval_act,eval_gen,eval_sign T h D w p]
  rfl

lemma read_row (d : Row m S) (p : Occ w d) :
    E (row D p.val.val d.1 d.2) =
      tupleError T D w (.inr (.inr (.inr d))) p := by
  let u : Pos w := ⟨d.1::p.val.val,p.property⟩
  simp only [row,eqn_error,eval_act,eval_gen,join,eval_sign T h D w p.val]
  rw [show d.1 :: p.val.val = u.val from rfl,eval_sign T h D w u]
  rfl

end FiniteModules.Checks
