import Support.ClockStack

/-! Word calculations in the actual presented algebra of a two-stack
machine. Only the specified track commutations are used. -/
noncomputable section
namespace Stack.Negative
open Sec5.Linearize Stack.Letter
variable {X Q E : Type} (M : Machine X Q E)

abbrev R := Presented (rel M)
def val (w : W X Q) : R M := monomial (rel M) w
def sym (s : Letter X Q) : R M := val M [s]

lemma nil : val M [] = 1 := by simp [val,monomial,freeWord]

lemma cons (i : Letter X Q) (w : W X Q) : val M (i::w) = sym M i * val M w := by
  simp only [sym,val,monomial,freeWord,mul_one,map_mul]

lemma append (u v : W X Q) : val M (u++v) = val M u * val M v := by
  induction u with
  | nil => simp [nil]
  | cons i u ih =>
    rw [List.cons_append,cons,ih,cons,mul_assoc]

lemma law (i : Rule X Q E) :
    val M (rel M i).1 = RingQuot.mkAlgHom K (equations (rel M)) (freeRhs (rel M i).2) :=
  RingQuot.mkAlgHom_rel K (s := equations (rel M)) ⟨i,rfl,rfl⟩

lemma relates (i : Rule X Q E) (w v : W X Q) (he : rel M i = (w,some v)) :
    val M w = val M v := by
  have H := law M i
  rw [he] at H
  exact H

lemma killed (s : Q) : sym M a * sym M B * sym M (h s) = 0 := by
  have H := law M (.kill s)
  change val M [a,B,h s] =
    RingQuot.mkAlgHom K (equations (rel M)) 0 at H
  rw [map_zero,cons,cons,← mul_assoc] at H
  exact H

lemma comm (i : Rule X Q E) (x y : Letter X Q) (he : rel M i = swap x y) :
    Commute (sym M x) (sym M y) := by
  have hrel := relates M i [x,y] [y,x] he
  rw [cons,cons M y [x]] at hrel
  exact hrel

lemma comm_list (z : R M) (d : X → Letter X Q) (hc : ∀ x, Commute z (sym M (d x)))
    (w : List X) : Commute z (val M (w.map d)) := by
  induction w with
  | nil => rw [List.map_nil,nil];exact Commute.one_right _
  | cons i w ih =>
    rw [List.map_cons,cons]
    exact (hc i).mul_right ih

def L (x : List X) := val M (x.map l)
def Y (y : List X) := val M (y.map r)
def block (x y : List X) := L M x * Y M y
def Z (u : Core X Q) := block M u.x u.y * sym M C

lemma left_right (x y : List X) : Commute (L M x) (Y M y) := by
  apply Commute.symm
  apply comm_list
  intro i
  exact (comm_list M _ r (fun j => comm M (.lr i j) _ _ rfl) y).symm

lemma block_pref (u : Core X Q) (x y : List X) :
    block M (x++u.x) (y++u.y) = block M x y * block M u.x u.y := by
  have hl : L M (x++u.x) = L M x * L M u.x := by rw [L,List.map_append,append];rfl
  have hy : Y M (y++u.y) = Y M y * Y M u.y := by rw [Y,List.map_append,append];rfl
  rw [block,hl,hy,mul_assoc,← mul_assoc (L M u.x),(left_right M _ _).eq]
  simp only [block,mul_assoc]

lemma word_eq (u : Core X Q) : val M (word u) = Z M u * sym M (q u.q) := by
  rw [word,append,append,cons,← mul_assoc _ (sym M C) _]
  rfl

lemma word_pref (u : Core X Q) (x y : List X) :
    val M (word (u.pref x y)) = block M x y * val M (word u) := by
  rw [word_eq,word_eq, Z, Z]
  simp only [Core.pref,block_pref,mul_assoc]

end Stack.Negative
