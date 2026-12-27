import Support.JointBits

/-! A classical third answer bit may be added to a four-outcome
coordinate measurement without changing the two marginal signs. -/
noncomputable section
namespace Joint
open Gadget Play Finset
variable {n : Type} [Fintype n] [DecidableEq n] (c : Coordinates (Mat n)) (z : Site → Bool)

def place : PVM A n where
  P x := if x.2 = z x.1 then c.p x.1 else 0
  adj x := by
    split
    · exact c.sa _
    · simp
  sq x := by split <;> simp [c.idemp]
  ortho x y h := by
    by_cases a : x.2 = z x.1
    · by_cases b : y.2 = z y.1
      · have ne : x.1 ≠ y.1 := fun e => h (Prod.ext e (by rw [a,e,b]))
        rw [if_pos a,if_pos b,c.orth _ _ ne]
      · rw [if_neg b,mul_zero]
    · rw [if_neg a,zero_mul]
  full := by
    rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun i _ => ?_).trans c.total
    simp

lemma read (f : A → Bool) :
    (place c z).obs f = ∑ i, twist (f (i,z i)) (c.p i) := by
  rw [PVM.obs,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (z i)]
  · simp [place,twist]
  · intro t _ ne
    simp [place,ne]
  · simp

lemma read_of_eigen (f : A → Bool) (X : Mat n)
    (h : ∀ i, X * c.p i = twist (f (i,z i)) (c.p i)) :
    (place c z).obs f = X := by
  rw [read]
  simp_rw [← h,← mul_sum,c.total,mul_one]

lemma read_axis (t : Bool) :
    (place c z).obs (Vanish.Context.axis Prod.fst t) = c.Z t := by
  apply read_of_eigen
  intro i
  rw [c.eigen]
  change pol (bit t i) (c.p i) = twist (decide (bit t i ≠ 0)) (c.p i)
  by_cases h : bit t i = 0 <;> simp [pol,twist,h]

lemma read_pair (i j : Site) (h : i ≠ j) :
    (place c z).obs (Vanish.Context.pair Prod.fst i j) =
      1 - ((c.p i + c.p j) + (c.p i + c.p j)) := by
  apply read_of_eigen
  intro k
  rw [sub_mul,one_mul,add_mul,add_mul]
  by_cases hi : k = i
  · subst k
    simp [Vanish.Context.pair,Vanish.Context.member,c.idemp,c.orth _ _ h.symm,twist]
  by_cases hj : k = j
  · subst k
    simp [Vanish.Context.pair,Vanish.Context.member,c.idemp,c.orth _ _ h,twist]
  simp [Vanish.Context.pair,Vanish.Context.member,hi,hj,c.orth _ _ (Ne.symm hi),
    c.orth _ _ (Ne.symm hj),twist]

theorem coordinates :
    ∃ p : PVM A n, p.obs a = c.Z false ∧ p.obs b = c.Z true ∧
      ∀ i j : Site, i ≠ j → p.obs (Vanish.Context.pair Prod.fst i j) =
        1 - ((c.p i + c.p j) + (c.p i + c.p j)) :=
  ⟨place c (fun _ => false),read_axis c _ false,read_axis c _ true,read_pair c _⟩

end Joint
