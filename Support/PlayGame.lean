import Support.PlayPair

/-! On each draw the game compares the two prescribed predicates
or asks both players the same question on one side. These three
branches have equal probabilities. Only the question is visible. -/
noncomputable section
namespace Play
open Matrix Finset Sec7
open scoped Matrix.Norms.Frobenius Classical

abbrev Index (Q A : Type) := Q × (A → Bool)
structure Game (Q A Ω : Type) [Fintype Ω] where
  μ : Ω → ℝ
  nn : ∀ w, 0 ≤ μ w
  total : ∑ w, μ w = 1
  l : Ω → Index Q A
  r : Ω → Index Q A

structure Strategy (Q A n m : Type) [Fintype A] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] where
  T : Matrix n m ℂ
  norm : ‖T‖ = 1
  alice : Q → PVM A n
  bob : Q → PVM A m

variable {n m Q A Ω : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Fintype A] [Fintype Ω] (G : Game Q A Ω) (s : Strategy Q A n m)

def Strategy.U (i : Index Q A) := (s.alice i.1).obs i.2
def Strategy.V (i : Index Q A) := (s.bob i.1).obs i.2
def Strategy.sync (q : Q) := cost s.T (s.alice q) (s.bob q) Eq
def Strategy.mirror (i : Index Q A) := ‖s.U i * s.T - s.T * s.V i‖
lemma Strategy.sync_nn (q : Q) : 0 ≤ s.sync q := cost_nn _ _ _ _
lemma Strategy.mirror_le (i : Index Q A) : s.mirror i ^ 2 ≤ 4 * s.sync i.1 :=
  Play.self s.T (s.alice _) (s.bob _) _

namespace Game
def disagree (w : Ω) :=
  cost s.T (s.alice (G.l w).1) (s.bob (G.r w).1)
    (fun a b => (G.l w).2 a = (G.r w).2 b)
def part (w : Ω) := (s.sync (G.l w).1 + s.sync (G.r w).1 + G.disagree s w) / 3
def loss := ∑ w, G.μ w * G.part s w
theorem range (w : Ω) : 0 ≤ G.part s w ∧ G.part s w ≤ 1 := by
  have a (q : Q) : s.sync q ≤ 1 := by
    unfold Strategy.sync
    exact (cost_le _ _ _ _).trans (by rw [s.norm,one_pow])
  have b : G.disagree s w ≤ 1 := by
    unfold disagree
    exact (cost_le _ _ _ _).trans (by rw [s.norm,one_pow])
  have c : 0 ≤ G.disagree s w := cost_nn _ _ _ _
  unfold part
  constructor
  · linarith only [c,s.sync_nn (G.l w).1,s.sync_nn (G.r w).1]
  · linarith only [b,a (G.l w).1,a (G.r w).1]

theorem valid : 0 ≤ G.loss s ∧ G.loss s ≤ 1 := by
  refine ⟨sum_nonneg fun w _ => mul_nonneg (G.nn w) (G.range s w).1,?_⟩
  exact (sum_le_sum fun w _ => mul_le_of_le_one_right (G.nn w) (G.range s w).2).trans_eq G.total

def Z (w : Ω) := s.U (G.l w) - s.U (G.r w)

theorem bound (w : Ω) : ‖G.Z s w * s.T‖^2 ≤ 24 * G.part s w := by
  let i := G.l w
  let j := G.r w
  let a := s.U i * s.T - s.T * s.V j
  let b := s.U j * s.T - s.T * s.V j
  have ha : ‖a‖^2 = 4 * G.disagree s w := Play.compare s.T (s.alice i.1) (s.bob j.1) i.2 j.2
  have hb : ‖b‖^2 ≤ 4 * s.sync j.1 := s.mirror_le j
  have he : G.Z s w * s.T = a - b := by rw [Z,Matrix.sub_mul]; exact (sub_sub_sub_cancel_right _ _ _).symm
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans ?_
  change _ ≤ 24 * ((s.sync i.1 + s.sync j.1 + G.disagree s w) / 3)
  nlinarith only [sq_nonneg (‖a‖ - ‖b‖),ha,hb,s.sync_nn i.1]

theorem residual : (∑ w, G.μ w * ‖G.Z s w * s.T‖^2) ≤ 24 * G.loss s := by
  rw [loss,Finset.mul_sum]
  exact sum_le_sum fun w _ => by
    rw [mul_left_comm (24:ℝ)]
    exact mul_le_mul_of_nonneg_left (G.bound s w) (G.nn w)

end Game
end Play
