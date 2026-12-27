import Support.GadgetMatrix

/-! Every signed relation between prescribed, independently stored
unitary edges admits the fresh commuting triangle in the four-block model. -/
namespace Gadget.Model
variable {R : Type*} [Ring R]

theorem embed_inj : Function.Injective (embed (R:=R)) := by
  intro u v h
  have e := congrArg (fun m : Four R => m 0 0) h
  simpa [embed,block,spike] using e

theorem embed_twist (n : Bool) (u : R) : embed (twist n u) = twist n (embed u) := by
  rw [embed,embed,twist_block]
  congr 1; funext i
  by_cases e : i = 0 <;> cases n <;> simp [spike,e,twist]

theorem embed_mul (u v : R) : embed (u*v) = embed u * embed v :=
  (spike_mul 0 u v).symm

variable [StarRing R] {u v w : R} {i j k : Site}
variable {V : Site → R}

def gauge (V : Site → R) (s : Site) : Four R :=
  block s (fun i => V i * star (V (i+s)))

theorem gauge_mul (h : ∀ i, IsU (V i)) (s t : Site) :
    gauge V s * gauge V t = gauge V (s+t) := by
  rw [gauge,gauge,gauge,prod]
  congr 1; funext i
  rw [mul_assoc,← mul_assoc (star _),(h _).left,one_mul,add_assoc]

theorem gauge_obs (h : ∀ i, IsU (V i)) (s : Site) : Obs (gauge V s) := by
  constructor
  · rw [gauge_mul h,twice,gauge,← identity]
    congr 1; funext i; rw [add_zero,(h i).right]
  · simp [gauge,adjoint]

theorem matching (h : ∀ i, IsU (V i)) (i j : Site) :
    (frame R).Matches i j (gauge V (i+j)) :=
  ⟨gauge_obs h _,fun t => shift _ t _⟩

theorem signed {F : Four R} (h : (frame R).Matches i j F) (n : Bool) :
    (frame R).Matches i j (twist n F) :=
  ⟨h.sign.tw n,by intro t; rw [twist_mul,mul_twist,h.shift]⟩

theorem gauge_read (h : ∀ i, IsU (V i)) (i j : Site) :
    (frame R).read i j (gauge V (i+j)) = embed (V i * star (V j)) := by
  rw [gauge,read _ _ _ (matching h i j),← add_assoc,twice,zero_add]

theorem triple (h : ∀ i, IsU (V i)) (n : Bool) (i j k : Site) :
    Line n (gauge V (i+j)) (gauge V (j+k)) (twist n (gauge V (i+k))) := by
  apply Line.make (gauge_obs h _) (gauge_obs h _)
  · unfold Commute SemiconjBy
    rw [gauge_mul h,gauge_mul h,add_comm (i+j)]
  · rw [twist_twice,gauge_mul h,← add_assoc,back]

def single (u : R) (i : Site) (t : Site) : R := if t=i then u else 1
def slot (u : R) (i j : Site) : Four R := gauge (single u i) (i+j)

lemma singleU (hu : IsU u) (i t : Site) : IsU (single u i t) := by
  unfold single; split
  · exact hu
  · exact IsU.one

theorem slot_match (hu : IsU u) (i j : Site) : (frame R).Matches i j (slot u i j) :=
  matching (singleU hu i) i j

theorem slot_read (hu : IsU u) (ij : i ≠ j) :
    (frame R).read i j (slot u i j) = embed u := by
  rw [slot,gauge_read (singleU hu i)]
  simp [single,Ne.symm ij]

theorem read_twist (i j : Site) (M : Four R) (n : Bool) :
    (frame R).read i j (twist n M) = twist n ((frame R).read i j M) := by
  rw [Frame.read,Frame.read,mul_twist,twist_mul,twist_mul]

/-- No agreement is needed off the three tested edges. -/
theorem realize {F G H : Four R} {n : Bool} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (hf : (frame R).Matches i j F) (hg : (frame R).Matches j k G)
    (hh : (frame R).Matches i k H) (hu : IsU u) (hv : IsU v)
    (ef : (frame R).read i j F = embed u) (eg : (frame R).read j k G = embed v)
    (eh : (frame R).read i k H = embed w) (eq : u*v = twist n w) :
    (frame R).Gate n i j k F G H := by
  let V := fun t : Site => if t=i then u else if t=k then star v else 1
  have h (t : Site) : IsU (V t) := by
    unfold V; split
    · exact hu
    · split
      · exact hv.adj
      · exact IsU.one
  have vi : V i = u := by simp [V]
  have vj : V j = 1 := by simp [V,Ne.symm ij,jk]
  have vk : V k = star v := by simp [V,Ne.symm ik]
  refine ⟨_,_,_,matching h i j,matching h j k,signed (matching h i k) n,
    triple h n i j k, (frame R).compare_of_read (matching h i j) hf ?_,
    (frame R).compare_of_read (matching h j k) hg ?_,
    (frame R).compare_of_read (signed (matching h i k) n) hh ?_⟩
  · rw [gauge_read h,vi,vj,star_one,mul_one,ef]
  · rw [gauge_read h,vj,vk,star_star,one_mul,eg]
  · rw [read_twist,gauge_read h,vi,vk,star_star,eq,embed_twist,twist_twice,eh]

theorem gate_iff (n : Bool) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (hu : IsU u) (hv : IsU v) (hw : IsU w) :
    (frame R).Gate n i j k (slot u i j) (slot v j k) (slot w i k) ↔ u*v = twist n w := by
  constructor
  · intro h
    have e := (frame R).extract ij jk ik h
    rw [slot_read hu ij,slot_read hv jk,slot_read hw ik,← embed_mul,← embed_twist] at e
    exact embed_inj e
  exact realize ij jk ik (slot_match hu _ _) (slot_match hv _ _) (slot_match hw _ _)
    hu hv (slot_read hu ij) (slot_read hv jk) (slot_read hw ik)

end Gadget.Model
