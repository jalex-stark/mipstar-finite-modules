import Support.ClockNegativeWords

/-! A single suffix replacement advances both counters. An ordinary
configuration can switch to check mode precisely at an exposed C. -/
noncomputable section
namespace Stack.Negative
open Sec5.Linearize Stack.Letter
variable {X Q E : Type} (M : Machine X Q E)

lemma com_a (x y : List X) : Commute (sym M a) (block M x y) :=
  (comm_list M _ l (fun i => comm M (.al i) _ _ rfl) x).mul_right
    (comm_list M _ r (fun i => comm M (.ar i) _ _ rfl) y)

lemma com_b (x y : List X) : Commute (sym M b) (block M x y) :=
  (comm_list M _ l (fun i => comm M (.bl i) _ _ rfl) x).mul_right
    (comm_list M _ r (fun i => comm M (.br i) _ _ rfl) y)

lemma com_B (x y : List X) : Commute (sym M B) (block M x y) :=
  (comm_list M _ l (fun i => comm M (.Bl i) _ _ rfl) x).mul_right
    (comm_list M _ r (fun i => comm M (.Br i) _ _ rfl) y)

lemma shift (e : E) :
    val M (word (M.src e)) = sym M a * sym M b * val M (word (M.dst e)) := by
  have he := relates M (.shift e) (word (M.src e)) (a :: b :: word (M.dst e)) rfl
  rw [cons,cons,← mul_assoc] at he
  exact he

theorem advance {u v : Core X Q} (huv : step M u v) :
    Z M u * sym M (q u.q) = sym M a * sym M b * (Z M v * sym M (q v.q)) := by
  rw [← word_eq,← word_eq]
  obtain ⟨e,x,y,rfl,rfl⟩ := huv
  rw [word_pref,word_pref,shift,← mul_assoc,
    ((com_a M x y).mul_left (com_b M x y)).symm.eq,mul_assoc]

lemma check (u : Core X Q) :
    Z M u * sym M (q u.q) = Z M u * sym M (h u.q) := by
  have e := relates M (.enter u.q) [C,q u.q] [C,h u.q] rfl
  rw [cons,cons M C [h u.q]] at e
  rw [Z,mul_assoc,mul_assoc]
  exact congrArg (block M u.x u.y * ·) e

lemma cancel (s : Q) : sym M a * sym M b * sym M (h s) = sym M c * sym M (h s) := by
  have e := relates M (.pair s) [a,b,h s] [c,h s] rfl
  rw [cons,cons,← mul_assoc,cons M c [h s]] at e
  exact e

def run (u : ℕ → Core X Q) (steps : ∀ i, step M (u i) (u (i+1))) :
    ClockRun.Run (monomial (rel M) (input (u 0))) where
  A := 1
  B := sym M B
  a := sym M a
  b := sym M b
  c := sym M c
  Z i := Z M (u i)
  q i := sym M (q (u i).q)
  h i := sym M (h (u i).q)
  start := by
    change val M (B :: word (u 0)) = _
    rw [one_mul,cons,word_eq]
  step i := advance M (steps i)
  enter i := check M _
  cancel i := cancel M _
  kill i := killed M _
  ab := comm M .ab _ _ rfl
  aB := comm M .aB _ _ rfl
  ac := comm M .ac _ _ rfl
  bc := comm M .bc _ _ rfl
  Bc := comm M .Bc _ _ rfl
  aZ i := (com_a M _ _).mul_right (comm M .aC _ _ rfl)
  bZ i := (com_b M _ _).mul_right (comm M .bC _ _ rfl)
  BZ i := (com_B M _ _).mul_right (comm M .BC _ _ rfl)

end Stack.Negative
