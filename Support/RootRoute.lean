import Support.RootChart

noncomputable section
namespace RootSOS.Reaches
open YesRead
variable {F G A I : Type} [Group G] {x : A → G} {g h : G} {m n : ℕ}

lemma one (x : A → G) (m : ℕ) : Reaches x m 1 := ⟨[],by simp,by simp⟩
lemma self (x : A → G) (a : A) : Reaches x 1 (x a) := ⟨[a],le_rfl,by simp⟩
lemma mono (p : Reaches x m g) (e : m ≤ n) : Reaches x n g := by
  obtain ⟨w,l,t⟩ := p
  exact ⟨w,l.trans e,t⟩
lemma mul (p : Reaches x m g) (q : Reaches x n h) : Reaches x (m+n) (g*h) := by
  obtain ⟨w,l,t⟩ := p
  obtain ⟨v,k,r⟩ := q
  exact ⟨w++v,by rw [List.length_append]; omega,by rw [List.map_append,List.prod_append,t,r]⟩

lemma prod (w : List I) (a : I → G) (p : ∀ i, Reaches x m (a i)) :
    Reaches x (w.length*m) (w.map a).prod := by
  induction w with
  | nil => exact one _ _
  | cons i w ih =>
    rw [List.length_cons,add_mul,one_mul,add_comm,List.map_cons,List.prod_cons]
    exact (p i).mul ih

lemma sum [AddCommMonoid F] [Fintype I] (a : F → G)
    (z : a 0 = 1) (ad : ∀ u v, a (u+v) = a u * a v) (b : I → F)
    (p : ∀ i, Reaches x m (a (b i))) :
    Reaches x (Fintype.card I*m) (a (∑ i, b i)) := by
  classical
  suffices ∀ s : Finset I, Reaches x (s.card*m) (a (∑ i ∈ s, b i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,z]; exact one _ _
  | @insert i s h ih =>
    rw [Finset.sum_insert h,ad,Finset.card_insert_of_notMem h,add_mul,one_mul,add_comm]
    exact (p i).mul ih

lemma chain {N R : Type} [Fintype N] [DecidableEq N] [Ring R] [Algebra (ZMod 2) R]
    {u : A → (Matrix N N R)ˣ} {i j k : N} (ij : i ≠ j) (jk : j ≠ k)
    (ik : i ≠ k) (r : R) (p : Reaches u m (root ij r)) (q : Reaches u n (root jk 1)) :
    Reaches u (2*(m+n)) (root ik r) := by
  have inv (a b : N) (h : a ≠ b) (v : R) : (root h v)⁻¹ = root h v := by
    have hv : v+v=0 := by
      simpa only [add_smul,one_smul,zero_smul] using
        congrArg (fun c : ZMod 2 => c • v) (show (1:ZMod 2)+1=0 by decide)
    apply inv_eq_of_mul_eq_one_right
    rw [← root_linear,hv]
    exact Units.ext (U_zero _ _)
  have e := comm_root ij jk ik r (1:R)
  rw [mul_one,YesRead.comm,inv,inv] at e
  rw [← e,two_mul]
  exact (p.mul q).mul (p.mul q)

end RootSOS.Reaches
