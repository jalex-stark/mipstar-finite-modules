import Support.QuotRoot

/-!
A column fixes a point if every root with that column does. We prove two
transport rules for arbitrary group actions, using only the three Steinberg
identities. These cover elementary changes in a complement and a coordinate
exchange involving the exceptional coordinate.
-/
noncomputable section
open Sec5.Linearize
namespace Improve.Bit.System
variable {m : ℕ} {E L X : Type} [Ring E] [Group L] [MulAction L X]
    (T : System m E L) (two : ∀ r : E, r+r = 0)

def Column (k : Fin m) (z : X) : Prop := ∀ i, i ≠ k → ∀ r, T.x i k r • z = z

include two in
lemma sq {i j : Fin m} (h : i ≠ j) (r : E) : T.x i j r * T.x i j r = 1 := by
  rw [← T.root_add h, two]
  apply mul_right_cancel (b := T.x i j 0)
  rw [← T.root_add h,add_zero,one_mul]

lemma chain_act {i j k : Fin m} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (r s : E) (z : X) :
    T.x i j r • T.x j k s • z = T.x i k (r*s) • T.x j k s • T.x i j r • z := by
  rw [← mul_smul,T.chain ij jk ik,mul_smul,mul_smul]

lemma commute {i j k l : Fin m} (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k)
    (r s : E) (z : X) :
    T.x i j r • T.x k l s • z = T.x k l s • T.x i j r • z := by
  rw [← mul_smul,T.disjoint ij kl il jk,mul_smul]

theorem preserve {i j k : Fin m} (ij : i ≠ j) (ik : i ≠ k)
    {z : X} (a : T.Column k z) : T.Column k (T.x i j 1 • z) := by
  intro l lk r
  by_cases jl : j = l
  · subst l
    have c := T.chain_act ij lk ik 1 r z
    rw [one_mul,a j lk, T.commute ik lk ik lk.symm,T.commute ik ij ij ik.symm,a i ik] at c
    exact c.symm
  · rw [T.commute lk ij (Ne.symm jl) ik.symm,a l lk]

def swap (i j : Fin m) := T.x i j 1 * (T.x j i 1 * T.x i j 1)

include two in
lemma swap_eq {p b l : Fin m} (pb : p ≠ b) (lp : l ≠ p) (lb : l ≠ b) (r : E) :
    T.x l b r * T.swap p b = T.swap p b * T.x l p r := by
  let A := T.x p b 1
  let B := T.x b p 1
  let C := T.x l b r
  let D := T.x l p r
  have ac : C*A = A*C := T.disjoint lb pb lb pb.symm _ _
  have bd : D*B = B*D := T.disjoint lp pb.symm lp pb _ _
  have dc : D*C = C*D := T.disjoint lp lb lb lp.symm _ _
  have da : D*A = C*(A*D) := by simpa [D,A,C] using T.chain lp pb lb r 1
  have cb : C*B = D*(B*C) := by simpa [C,B,D] using T.chain lb pb.symm lp r 1
  have cc : C*C = 1 := T.sq two lb r
  change C * (A * (B * A)) = (A * (B * A)) * D
  rw [← mul_assoc,ac,mul_assoc,← mul_assoc C,cb,mul_assoc D,mul_assoc B,ac,
    ← mul_assoc B,← mul_assoc D,← mul_assoc D,bd,mul_assoc B,da]
  simp only [mul_assoc]
  rw [dc,← mul_assoc C,ac,mul_assoc A,← mul_assoc C,cc,one_mul]

include two in
theorem exchange {p b : Fin m} (pb : p ≠ b) {z : X}
    (a : ∀ k, k ≠ b → T.Column k z) {k : Fin m} (kp : k ≠ p) :
    T.Column k (T.swap p b • z) := by
  by_cases kb : k = b
  · subst k
    have outside (l : Fin m) (lp : l ≠ p) (lb : l ≠ b) (r : E) :
        T.x l b r • T.swap p b • z = T.swap p b • z := by
      rw [← mul_smul,T.swap_eq two pb lp lb,mul_smul,a p pb l lp]
    intro l lb r
    by_cases lp : l = p
    · subst l
      obtain ⟨t,tp,tb⟩ : ∃ t : Fin m, t ≠ p ∧ t ≠ b := by
        have h : ({p,b} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
          simp [pb]
          have := T.rank
          omega
        obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card h
        exact ⟨t,by simpa using ht⟩
      have fixed : T.Column t (T.swap p b • z) := by
        rw [swap,mul_smul,mul_smul]
        exact T.preserve pb tp.symm (T.preserve pb.symm tb.symm (T.preserve pb tp.symm (a t tb)))
      have c := T.chain_act tp.symm tb pb 1 r (T.swap p b • z)
      rw [one_mul,fixed p tp.symm,outside t tp tb,fixed p tp.symm] at c
      exact c.symm
    · exact outside l lp lb r
  · rw [swap,mul_smul,mul_smul]
    exact T.preserve pb kp.symm (T.preserve pb.symm (Ne.symm kb) (T.preserve pb kp.symm (a k kb)))

end Improve.Bit.System
