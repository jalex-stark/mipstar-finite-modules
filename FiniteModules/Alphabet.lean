import FiniteModules.Systems

/-! The fixed alphabet consists of the positive auxiliary and ambient
generators and one flip. A negative occurrence always means the adjoint.
There is no independent variable for an inverse or a suffix. -/
noncomputable section
namespace FiniteModules.Checks
open Gadget Published Sec7 Sec7.BinTransport Sec4.Characters Improve.Bit.Canonical
variable {m : ℕ} {S H N : Type} [Fintype N] [DecidableEq N]

abbrev Alphabet (m : ℕ) (S H : Type) := H ⊕ Letter m S ⊕ Unit
abbrev Text (m : ℕ) (S H : Type) := List (Term (Alphabet m S H))

def aux : H ⊕ H → Term (Alphabet m S H)
  | .inl x => .label (.inl x)
  | .inr x => .inv (.inl x)

def gen : Symbols m S → Term (Alphabet m S H)
  | .inl s => .label (.inr (.inl s))
  | .inr s => .inv (.inr (.inl s))

def flip : Term (Alphabet m S H) := .label (.inr (.inr ()))

def assignment (T : Trial m S H N) : Alphabet m S H → Mat N :=
  Sum.elim (T.W ∘ FreeGroup.of) (Sum.elim T.u (fun _ => T.J))

section Decode
variable (u : Alphabet m S H → Mat N) (hu : ∀ a, Un (u a))

def lift := FreeGroup.lift (fun x : H =>
  (⟨u (.inl x),(hu _).left,(hu _).right⟩ : Matrix.unitaryGroup N ℂ))

def trial : Trial m S H N where
  W := (Matrix.unitaryGroup N ℂ).subtype.comp (lift u hu)
  u s := u (.inr (.inl s))
  J := u (.inr (.inr ()))

theorem unitary : (trial u hu).Unitary := by
  exact ⟨fun g => ⟨(lift u hu g).property.1,(lift u hu g).property.2⟩,
    fun _ => hu _,hu _⟩

theorem recovers : assignment (trial u hu) = u := by
  funext a
  rcases a with x|s|⟨⟩
  · change (lift u hu (FreeGroup.of x)).val = _
    rw [lift, FreeGroup.lift_apply_of]
  · rfl
  · rfl
end Decode

variable (T : Trial m S H N)
theorem assigned (h : T.Unitary) : ∀ a, Un (assignment T a) := by
  rintro (x|s|⟨⟩)
  · exact h.1 _
  · exact h.2.1 s
  · exact h.2.2

def eval := Word.eval 1 (assignment T)
lemma empty : eval T [] = 1 := rfl
lemma join (x y : Text m S H) : eval T (x ++ y) = eval T x * eval T y := by
  induction x with
  | nil => exact (one_mul _).symm
  | cons a x ih =>
    unfold eval at *
    rw [List.cons_append,Word.eval,Word.eval,ih,mul_assoc]

lemma single (a : Term (Alphabet m S H)) : eval T [a] = a.eval 1 (assignment T) :=
  mul_one _

lemma invert (a : Term (Alphabet m S H)) :
    (Word.invert a).eval 1 (assignment T) = star (a.eval 1 (assignment T)) := by
  cases a <;> simp [Term.eval,Word.invert]

lemma eval_aux (h : T.Unitary) (x : H ⊕ H) :
    (aux x).eval 1 (assignment T) = T.U x := by
  cases x with
  | inl x => rfl
  | inr x =>
    change star (T.W (FreeGroup.of x)) = T.W ((FreeGroup.of x)⁻¹)
    exact left_inv_eq_right_inv (h.1 _).left (by rw [← map_mul,mul_inv_cancel,map_one])

lemma eval_gen (s : Symbols m S) : (gen s).eval 1 (assignment T) = letters T.u s := by
  cases s <;> rfl

lemma eval_h (h : T.Unitary) (l : List (H ⊕ H)) :
    eval T (l.map aux) = word T.U l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold eval at *
    rw [List.map_cons,Word.eval,eval_aux T h,ih,cons_word]

lemma raw (l : List (H ⊕ H)) : word T.U l = T.W (Cells.raw l) := by
  induction l with
  | nil => rw [nil_word,Cells.raw,map_one]
  | cons i l ih =>
    rw [cons_word,ih]
    cases i <;> rw [Cells.raw,map_mul] <;> rfl

lemma eval_l (l : List (Symbols m S)) :
    eval T (l.map gen) = word (letters T.u) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold eval at *
    rw [List.map_cons,Word.eval,eval_gen,ih,cons_word]

def act (g : Term (Alphabet m S H)) (x : Text m S H) := g :: (x ++ [Word.invert g])
lemma eval_act (g : Term (Alphabet m S H)) (x : Text m S H) :
    eval T (act g x) = g.eval 1 (assignment T) * eval T x * star (g.eval 1 (assignment T)) := by
  change g.eval 1 (assignment T) * eval T (x ++ [Word.invert g]) = _
  rw [join,single,invert,mul_assoc]

def sign (D : Layout m S H) (v : List S) (i : V m) : Text m S H :=
  if i = 0 then [] else (D.spell v i).map aux

lemma eval_sign (h : T.Unitary) (D : Layout m S H) (w : List S) (v : Pos w) (i : V m) :
    eval T (sign D v.val i) = T.Z D w (v,i) := by
  simp only [Trial.Z, Layout.sign, sign]
  split
  · rfl
  · exact eval_h T h _

end FiniteModules.Checks
