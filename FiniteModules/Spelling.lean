import FiniteModules.Blocks

/-! The literal words sent to the verifier. We only need a computable bound
on expanded length. Commutator inputs below evaluate to involutions. -/
noncomputable section
namespace FiniteModules.Spelling
open Blocks Parameters Sec7 Sec4.Characters Improve.Bit.Canonical

variable {G I S F : Type} {m : ℕ}

abbrev Text (I : Type) := List (I ⊕ I)
abbrev H (m : ℕ) (S F : Type) := Axis m S × F
abbrev Script (m : ℕ) (S F : Type) := Text (H m S F)

def eval [Group G] (u : I → G) (w : Text I) := FreeGroup.lift u (Cells.raw w)

def single (i : I) : Text I := [.inl i]
def comm (u v : Text I) := u ++ v ++ u ++ v

section Evaluation
variable [Group G] (u : I → G)

@[simp] lemma empty : eval u [] = 1 := by rw [eval,Cells.raw,map_one]

@[simp] lemma one (i) : eval u (single i) = u i := by
  simp [single,eval,Cells.raw]

@[simp] lemma append (x y) : eval u (x++y) = eval u x * eval u y := by
  have he : Cells.raw (x++y) = Cells.raw x * Cells.raw y := by
    induction x with
    | nil => simp [Cells.raw]
    | cons i l ih => cases i <;> simp [Cells.raw,ih,mul_assoc]
  rw [eval,he,map_mul]; rfl

lemma comm_eval {x y} {a b : G} (hx : eval u x = a) (hy : eval u y = b)
    (ha : a⁻¹ = a) (hb : b⁻¹ = b) : eval u (comm x y) = a*b*(b*a)⁻¹ := by
  simp only [comm,append,hx,hy,mul_inv_rev,ha,hb,mul_assoc]

end Evaluation
variable [Field F]

def az : Script m S F := comm (single (B,1)) (single (C,1))

def mid : List S → Script m S F
  | [] => single (D none,1)
  | s :: w => comm (comm (single (D (some s),1)) (single (B,1)))
      (comm (single (C,1)) (mid w))

def start (i : Fin m) (a : F) (w : List S) : Script m S F :=
  comm (comm (single (A i,a)) az) (mid w)

def finish (i : Fin m) (w : List S) : Script m S F :=
  comm (comm (start i 1 w) az) (single (E,1))

def spell (w : List S) (v : V m) : Script m S F :=
  (List.finRange m).flatMap fun i => if v i = 0 then [] else finish i w

def strip (s : I ⊕ I) := Sum.elim id id s

def normalize (s : Letter m S) (u : H m S F) : Script m S F :=
  match u.1 with
  | .inl i => if s.1.val.2 = i then start s.1.val.1 u.2 s.2.toList ++ single u else single u
  | .inr _ => single u

def layout (a : Index m) {l h : ℕ} (r : Fin h → Script m S F)
    (t : Fin l → List (Symbols m S)) : Layout m S (H m S F) where
  a := a
  hCount := h
  lCount := l
  aux := r
  ambient := t
  conjugate s i := normalize (strip s) (strip i)
  spell := spell

lemma spell_zero (w : List S) : spell (F := F) (m := m) w 0 = [] := by
  simp [spell]

lemma spelling (a : Index m) {l h : ℕ} (r : Fin h → Script m S F)
    (t : Fin l → List (Symbols m S)) (w : List S) (j : Pos w × V m) :
    (layout a r t).sign w j = spell j.1.val j.2 := by
  rw [Layout.sign]
  split
  · next he => rw [he,spell_zero]
  · rfl

end FiniteModules.Spelling
