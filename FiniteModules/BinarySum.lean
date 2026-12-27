import FiniteModules.Spelling

/-! Products of commuting involutions indexed by binary vectors. -/
noncomputable section
namespace FiniteModules.BinarySum
open Sec4.Characters Improve.Bit
variable {G : Type} [Group G] {m : ℕ} (f : Fin m → G)

def pick (v : V m) (i : Fin m) := if v i = 0 then (1:G) else f i
def read (v : V m) (l : List (Fin m)) := (l.map (pick f v)).prod
def label (v : V m) := read f v (List.finRange m)

lemma nil (v) : read f v [] = 1 := rfl

lemma cons (v) (i) (l) : read f v (i::l) = pick f v i * read f v l := by simp [read]

lemma empty (l) : read f 0 l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [cons,ih]; simp [pick]

lemma zero : label f 0 = 1 := empty f _

lemma coord_read (i : Fin m) (l : List (Fin m)) (hl : l.Nodup) :
    read f (coord i) l = if i ∈ l then f i else 1 := by
  induction l with
  | nil => simp [nil]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [cons,ih hl.2]
    by_cases hi : i = j
    · subst j; simp [pick,coord,hl.1]
    · simp [pick,coord,hi]

lemma basis (i) : label f (coord i) = f i := by
  rw [label,coord_read _ _ _ (List.nodup_finRange _),if_pos (List.mem_finRange _)]

lemma comm (a : G) (ha : ∀ i, a*f i = f i*a) (v) (l) :
    a*read f v l = read f v l*a := by
  induction l with
  | nil => rw [nil,one_mul,mul_one]
  | cons i l ih =>
    have h : a*pick f v i = pick f v i*a := by unfold pick; split <;> simp [ha]
    rw [cons,← mul_assoc,h,mul_assoc,ih,mul_assoc]

variable (twice : ∀ i, f i*f i = 1) (pairs : ∀ i j, f i*f j = f j*f i)

include twice in
lemma pick_add (v w : V m) (i : Fin m) : pick f (v+w) i = pick f v i * pick f w i := by
  rcases Binary.bit_cases (v i) with hv | hv <;> rcases Binary.bit_cases (w i) with hw | hw <;>
    simp [pick,hv,hw,twice,show (1:ZMod 2)+1 = 0 by decide]

include twice pairs in
theorem add (v w : V m) : label f (v+w) = label f v * label f w := by
  unfold label
  generalize List.finRange m = l
  induction l with
  | nil => rw [nil,nil,nil,one_mul]
  | cons i l ih =>
    have h (j) : pick f w i*f j = f j*pick f w i := by unfold pick; split <;> simp [pairs i j]
    rw [cons,cons,cons,pick_add f twice,ih,mul_assoc,← mul_assoc (pick f w i),
      comm f _ h,mul_assoc,mul_assoc]

include twice pairs in
theorem square (v) : label f v * label f v = 1 := by
  rw [← add f twice pairs,show v+v = 0 by
    funext i; exact (by decide : ∀ x : ZMod 2, x+x=0) (v i),zero]

/- It suffices to check the action on coordinate vectors. -/
include twice pairs in
theorem action (g : G) (a : Binary.Auto m)
    (basis_move : ∀ i, g*f i*g⁻¹ = label f (a (coord i))) (v : V m) :
    g*label f v*g⁻¹ = label f (a v) := by
  have he := coords v
  rw [ext_sum] at he
  rw [← he]
  apply Finset.sum_induction (p := fun w => g*label f w*g⁻¹ = label f (a w))
  · intro x y hx hy
    change g * label f x * g⁻¹ = _ at hx
    change g * label f y * g⁻¹ = _ at hy
    simp only [map_add,add f twice pairs]
    rw [← hx,← hy]
    group
  · simp [zero]
  · intro i _
    split
    · rw [basis,basis_move]
    · simp [zero]

end FiniteModules.BinarySum
