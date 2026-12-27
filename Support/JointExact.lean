import Support.JointPlace
import Support.JointSigns

/-! Exact context measurements for word gadgets. The parity of a line
is placed on the full support by assigning its last bit as a function
of the two coordinates. -/
noncomputable section
namespace Joint
open Play Gadget Finset
variable {n : Type} [Fintype n] [DecidableEq n] {X Y Z : Mat n} {w : Bool}

theorem pair (hx : Obs X) (hy : Obs Y) (hxy : Commute X Y) :
    ∃ p : PVM A n, p.obs a = X ∧ p.obs b = Y := by
  obtain ⟨p,e,f,_⟩ := coordinates (coords hx hy hxy)
  exact ⟨p,e,f⟩

theorem single (hx : Obs X) : ∃ p : PVM A n, p.obs a = X := by
  obtain ⟨p,e,_⟩ := pair hx hx (Commute.refl X)
  exact ⟨p,e⟩

def last (w : Bool) (i : Site) := xor (xor (a (i,false)) (b (i,false))) w

theorem forced (c : Coordinates (Mat n)) (w : Bool) :
    (place c (last w)).obs (Vanish.Context.parity a b g) =
      (place c (last w)).obs (fun _ => w) := by
  rw [read,read]
  refine sum_congr rfl fun i _ => ?_
  let t := xor (a (i,false)) (b (i,false))
  change twist (xor t (xor t w)) (c.p i) = twist w (c.p i)
  cases t <;> cases w <;> rfl

theorem line (h : Line w X Y Z) :
    ∃ p : PVM A n, p.obs a = X ∧ p.obs b = Y ∧ p.obs g = Z ∧
      p.obs (Vanish.Context.parity a b g) = p.obs (fun _ => w) := by
  let c := coords h.first h.second h.ab
  let p := place c (last w)
  have ha : p.obs a = X := read_axis c (last w) false
  have hb : p.obs b = Y := read_axis c (last w) true
  have hp : p.obs (Vanish.Context.parity a b g) = p.obs (fun _ => w) := forced c w
  refine ⟨p,ha,hb,?_,hp⟩
  rw [parity,ha,hb,constant,← h.product] at hp
  have q := congrArg (fun t => (X*Y)*t) hp
  simpa only [← mul_assoc (X*Y) (X*Y),(h.first.mul h.second h.ab).sq,one_mul] using q

lemma by_blocks (p : PVM A n) (h : ∀ t, X * p.P t = Y * p.P t) : X = Y := by
  have e := sum_congr (s₁ := univ) rfl (fun t _ => h t)
  simpa only [← mul_sum,p.full,mul_one] using e

theorem select (p : PVM A n) {P Y : Mat n}
    (ha : p.obs a = 1 - (P+P)) (hb : p.obs b = Y) :
    p.obs (Vanish.Context.select a b) = (1-P) + P*Y := by
  have hp : P + P = 1 - p.obs a := by rw [ha,sub_sub_cancel]
  apply by_blocks p
  intro t
  have e : P * p.P t = if a t then p.P t else 0 := by
    apply cancel
    rw [← add_mul,hp,sub_mul,one_mul,p.obs_right]
    cases a t <;> simp
  rw [p.obs_right,add_mul,sub_mul,one_mul,mul_assoc,← hb,p.obs_right]
  cases h : a t <;> cases k : b t <;> simp [Vanish.Context.select,h,k,e]

end Joint
