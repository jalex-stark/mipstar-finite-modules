import Support.StabWords

/-! Transport a corrected bit to all labels. Orbit paths use only
constant-generator tests, so their lengths do not contribute to M. -/
noncomputable section
open Finset Filter Topology Sec7 Sec5 Sec5.Tables Sec5.Selected
open Sec7.BinTransport (push permutations)
namespace Stabilizer

variable {G V C B D : Type} {Λ : Type*}
    (R : Rules V C B D (G ⊕ G)) (q : Sample G)

def subgen : B ⊕ B → FreeGroup G :=
  Sum.elim (fun b => Decompose.signed G (R.stab b))
    (fun b => (Decompose.signed G (R.stab b))⁻¹)

theorem subgen_flip (i : B ⊕ B) :
    subgen R (Equiv.sumComm B B i) = (subgen R i)⁻¹ := by
  cases i with
  | inl => rfl
  | inr => exact (inv_inv _).symm

def word (l : List C) : FreeGroup G := product (fun c => Decompose.signed G (R.constant c)) l

def target : List C → V
  | [] => R.first
  | t :: l => R.action t (target l)

variable [Fintype B] [Nonempty B]

theorem motion_input (x : Table V q.P) {d : ℝ}
    (hd : ∀ b, err q.P (push (permutations q.τ (R.stab b)) (x.bit R.first))
      (x.bit R.first) ≤ d) :
    motion q (subgen R) (x.bit R.first) ≤ d := by
  apply worst_le
  rintro (b|b)
  · change err q.P (act q (Decompose.signed G (R.stab b)) (x.bit R.first)) _ ≤ d
    rw [act_letter]
    exact hd b
  · change err q.P (act q (Decompose.signed G (R.stab b))⁻¹ (x.bit R.first)) _ ≤ d
    rw [act_inv,act_letter]
    exact hd b

omit [Fintype B] [Nonempty B] in
theorem path_input (x : Table V q.P) {r : ℝ}
    (hr : ∀ t v, err q.P (push (permutations q.τ (R.constant t)) (x.bit v))
      (x.bit (R.action t v)) ≤ r) (l : List C) :
    err q.P (act q (word R l) (x.bit R.first)) (x.bit (target R l)) ≤ l.length * r := by
  induction l with
  | nil => simp [word,product,target,err_self]
  | cons t l ih =>
    have hw : word R (t::l) = Decompose.signed G (R.constant t) * word R l := by simp [word,product]
    rw [hw,act_mul,target,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (err_triangle _ _ (act q (Decompose.signed G (R.constant t)) (x.bit (target R l))) _).trans
    rw [act_iso,act_letter]
    exact add_le_add ih (hr t _)

variable [AddCommGroup V] [DecidableEq V] (path : V → List C)

def seed (κ : ℝ) (x : Table V q.P) : q.α → Bool := by
  classical
  exact if x.bit R.first = (fun _ => false) then (fun _ => false)
    else correct q (subgen R) κ (x.bit R.first)

def paint (b : q.α → Bool) : Table V q.P :=
  ⟨fun v => if v = 0 then (fun _ => false) else act q (word R (path v)) b⟩

def project (κ : ℝ) (x : Table V q.P) : Table V q.P :=
  paint R q path (seed R q κ x)

@[simp] theorem project_zero (κ : ℝ) : project R q path κ 0 = 0 := by
  have he : seed R q κ 0 = (fun _ => false) := by
    simp only [seed, show (0 : Table V q.P).bit R.first = (fun _ => false) from rfl, if_true]
  rw [project,he]
  suffices h : (paint R q path (fun _ => false)).bit = (0 : Table V q.P).bit from congrArg Table.mk h
  funext v
  change (paint R q path (fun _ => false)).bit v = fun _ => false
  simp [paint,act]
  intro _
  rfl

@[simp] theorem project_at_zero (κ : ℝ) (x : Table V q.P) :
    (project R q path κ x).bit 0 = fun _ => false := by simp [project,paint]

omit [AddCommGroup V] [DecidableEq V] in
theorem seed_estimate {κ η : ℝ} (hη : 0 ≤ η)
    (he : ∀ b, motion q (subgen R) (correct q (subgen R) κ b) ≤ η ∧
      err q.P (correct q (subgen R) κ b) b ≤ cost κ * motion q (subgen R) b + η)
    (x : Table V q.P) :
    motion q (subgen R) (seed R q κ x) ≤ η ∧
      err q.P (seed R q κ x) (x.bit R.first) ≤ cost κ * motion q (subgen R) (x.bit R.first) + η := by
  unfold seed
  split
  · next hx =>
      rw [hx,err_self]
      have hm : motion q (subgen R) (fun _ => false) = 0 := by
        apply le_antisymm
        · apply worst_le
          intro i
          exact (err_self _ (fun _ => false)).le
        · rw [motion_eq]
          exact moved_nn _ _ _
      simp only [hm,mul_zero,zero_add,and_self,hη]
  · exact he _

variable [Fintype V]

def routeCost := (1:ℝ) + ∑ v : V, ((path v).length : ℝ)

omit [AddCommGroup V] [DecidableEq V] [Fintype B] [Nonempty B] in
theorem routeCost_ge : 1 ≤ routeCost path :=
  le_add_of_nonneg_right (sum_nonneg (fun _ _ => Nat.cast_nonneg _))

theorem projection_cost (reaches : ∀ v, v ≠ 0 → target R (path v) = v)
    (κ η : ℝ) (hη : 0 ≤ η)
    (he : ∀ b, motion q (subgen R) (correct q (subgen R) κ b) ≤ η ∧
      err q.P (correct q (subgen R) κ b) b ≤ cost κ * motion q (subgen R) b + η)
    (x : Table V q.P) (d r : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hstab : ∀ b, err q.P (push (permutations q.τ (R.stab b)) (x.bit R.first))
      (x.bit R.first) ≤ d)
    (hz : err q.P (x.bit 0) (fun _ => false) ≤ r)
    (hconst : ∀ t v, err q.P (push (permutations q.τ (R.constant t)) (x.bit v))
      (x.bit (R.action t v)) ≤ r) :
    dist x (project R q path κ x) ≤ cost κ*d + routeCost path*r + η := by
  apply dist_le
  intro v
  by_cases hv : v = 0
  · rw [hv,project_at_zero]
    linarith only [hz,mul_le_mul_of_nonneg_right (routeCost_ge path) hr,
      mul_nonneg (cost_nn κ) hd,hη]
  · change err q.P (x.bit v) (if v = 0 then (fun _ => false) else
      act q (word R (path v)) (seed R q κ x)) ≤ _
    rw [if_neg hv]
    refine (err_triangle _ _ (act q (word R (path v)) (x.bit R.first)) _).trans ?_
    rw [act_iso]
    have ht := path_input R q x hconst (path v)
    rw [reaches v hv,err_comm] at ht
    have hm := (seed_estimate R q hη he x).2
    rw [err_comm] at hm
    have hl : ((path v).length:ℝ) ≤ routeCost path := by
      unfold routeCost
      exact (single_le_sum (f := fun w => ((path w).length:ℝ))
        (fun _ _ => Nat.cast_nonneg _) (mem_univ v)).trans (le_add_of_nonneg_left zero_le_one)
    linarith only [ht,hm,mul_le_mul_of_nonneg_right hl hr,
      mul_le_mul_of_nonneg_left (motion_input R q x hstab) (cost_nn κ)]

omit [Fintype V] in
/-- A single estimate for finite lists of label transitions. Each transition
is either at zero or certified by a stabilizer word in the quotient. -/
theorem transport [Fintype Λ] {K : Type} [Fintype K] (rel : Λ → List (G ⊕ G))
    (s : K → G ⊕ G) (v w : K → V) (ok : K → Prop)
    (hz : ∀ k, ok k → (v k = 0 ↔ w k = 0))
    (hrel : ∀ k, ok k → v k ≠ 0 →
      Related rel (subgen R) (Decompose.signed G (s k) * word R (path (v k)))
        (word R (path (w k)))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (q : Sample G) b k, ok k →
      err q.P (push (permutations q.τ (s k)) ((paint R q path b).bit (v k)))
        ((paint R q path b).bit (w k)) ≤ L * (aggregate q rel + motion q (subgen R) b) := by
  obtain ⟨L,hL,he⟩ := family_bound rel (subgen R)
    (fun k => Decompose.signed G (s k) * word R (path (v k)))
    (fun k => word R (path (w k))) (fun k => ok k ∧ v k ≠ 0)
    (fun k h => hrel k h.1 h.2)
  refine ⟨L,hL,?_⟩
  intro q b k hk
  by_cases h : v k = 0
  · have hm : 0 ≤ motion q (subgen R) b := by rw [motion_eq]; exact moved_nn _ _ _
    simp only [paint, if_pos h, if_pos ((hz k hk).mp h)]
    exact (err_self q.P (fun _ => false)).le.trans (mul_nonneg hL (add_nonneg (aggregate_nn q rel) hm))
  · have hn : w k ≠ 0 := mt (hz k hk).mpr h
    have hh := he q b k ⟨hk,h⟩
    rw [act_mul,act_letter] at hh
    simpa only [paint,if_neg h,if_neg hn] using hh

end Stabilizer
