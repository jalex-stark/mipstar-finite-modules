import Support.PlayDilation
import Support.PlayExact

/-! Exact joint probabilities of arbitrary local effects after a common
dilation on each side. Bob's matrices already include the transpose. -/
noncomputable section
namespace Play
open Matrix Finset POVM
open scoped Classical Matrix.Norms.Frobenius ComplexOrder

variable {n m d k Q A Ω : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
  [Fintype d] [Fintype k] [DecidableEq d] [DecidableEq k] [Fintype A] [Fintype Ω]

def PVM.effects (p : PVM A n) : POVM A n where
  E := p.P
  pos i := by simpa only [p.adj,p.sq] using Matrix.posSemidef_conjTranspose_mul_self (p.P i)
  full := p.full

variable (T : Matrix n m ℂ)

theorem as_trace (p : PVM A n) (q : PVM A m) (a b : A) :
    prob T p q a b = (Tᴴ * p.P a * T * q.P b).trace.re := by
  rw [prob,gram]
  calc
    _ = (q.P b * (Tᴴ * p.P a * T * q.P b)).trace.re := by
      simp only [conjTranspose_mul,p.adj,q.adj,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (p.P a) (p.P a),p.sq]
    _ = _ := by rw [Matrix.trace_mul_comm,Matrix.mul_assoc _ (q.P b) (q.P b),q.sq]

variable (J : Matrix d n ℂ) (K : Matrix k m ℂ)

omit [DecidableEq d] [DecidableEq k] in
theorem lift_norm (h : ‖T‖ = 1) (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1) :
    ‖J * T * Kᴴ‖ = 1 := by
  have e : ‖J * T * Kᴴ‖^2 = ‖T‖^2 := by
    rw [gram,gram]
    calc
      _ = (K * (Tᴴ * (Jᴴ * J) * T * Kᴴ)).trace.re := by
        simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm,Matrix.mul_assoc _ Kᴴ K,hk,hj,Matrix.mul_one,Matrix.mul_one]
  rw [h] at e
  nlinarith only [norm_nonneg (J*T*Kᴴ),e]

omit [DecidableEq n] [DecidableEq m] in
theorem compress (p : PVM A d) (q : PVM A k) (a b : A) :
    prob (J*T*Kᴴ) p q a b = (Tᴴ * (Jᴴ * p.P a * J) * T * (Kᴴ * q.P b * K)).trace.re := by
  rw [as_trace]
  calc
    _ = (K * (Tᴴ * (Jᴴ * p.P a * J) * T * Kᴴ * q.P b)).trace.re := by
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

structure State (Q A n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Fintype A] where
  T : Matrix n m ℂ
  norm : ‖T‖ = 1
  alice : Q → POVM A n
  bob : Q → POVM A m

def State.joint (s : State Q A n m) (q r : Q) (a b : A) :=
  (s.Tᴴ * (s.alice q).E a * s.T * (s.bob r).E b).trace.re

def Strategy.joint (s : Strategy Q A n m) (q r : Q) :=
  prob s.T (s.alice q) (s.bob r)

theorem extension [Nonempty A] (s : State Q A n m) :
    ∃ t : Strategy Q A (Aux A n) (Aux A m), t.joint = s.joint ∧ t.T.rank ≤ s.T.rank := by
  let z := Classical.arbitrary A
  choose p hp using fun q => (s.alice q).dilate z
  choose u hu using fun r => (s.bob r).dilate z
  let J : Matrix (Aux A n) n ℂ := inc none
  let K : Matrix (Aux A m) m ℂ := inc none
  refine ⟨⟨J*s.T*Kᴴ,lift_norm s.T J K s.norm (iso _) (iso _),p,u⟩,?_,(Matrix.rank_mul_le_left (J*s.T) Kᴴ).trans (Matrix.rank_mul_le_right J s.T)⟩
  funext q r a b
  change prob (J*s.T*Kᴴ) (p q) (u r) a b = _
  rw [compress]
  unfold J K
  rw [hp,hu]
  rfl

end Play
