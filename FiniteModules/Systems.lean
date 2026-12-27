import FiniteModules.Format
import FiniteModules.Decoder

/-! Signed systems use the same normalized trace as the trial interface.
Reindexing an arbitrary finite exact solution preserves each error. On
the decoding side, uniform mass bounds every individual signed error. -/
noncomputable section
namespace FiniteModules.Packet
open Sec7 Gadget Wire MIPStar.Connes.AltPort Published Finset
variable {L N : Type} [Fintype N] [DecidableEq N]

def error (u : L → Mat N) (e : Eqn L) :=
  (matrixTrace N).Q (Word.eval 1 u e.lhs - twist e.neg (Word.eval 1 u e.rhs))

def Satisfies (l : File L) (u : L → Mat N) (δ : ℝ) :=
  (∀ a, Un (u a)) ∧ ∀ e ∈ l, error u e ≤ δ

def move := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin N)

theorem move_star (x : Mat N) : move (star x) = star (move x) := rfl

theorem q_move (x : Mat N) :
    (matrixTrace (Fin (Fintype.card N))).Q (move x) = (matrixTrace N).Q x := by
  have ht (y : Mat N) : (move y).trace = y.trace :=
    Equiv.sum_comp (Fintype.equivFin N).symm (fun i => y i i)
  change (star (move x) * move x).trace.re / (Fintype.card (Fin (Fintype.card N)) : ℝ) =
    (star x * x).trace.re / (Fintype.card N : ℝ)
  rw [← move_star,← map_mul,ht,Fintype.card_fin]

theorem word_move (u : L → Mat N) (l : List (Term L)) :
    Word.eval 1 (move ∘ u) l = move (Word.eval 1 u l) := by
  induction l with
  | nil => exact (map_one _).symm
  | cons a l ih =>
    rw [Word.eval,Word.eval,ih,map_mul]
    cases a <;> simp only [Term.eval,Function.comp_apply,map_one,move_star]

theorem error_move (u : L → Mat N) (e : Eqn L) : error (move ∘ u) e = error u e := by
  have ht (b : Bool) (x : Mat N) : twist b (move x) = move (twist b x) := by
    cases b <;> simp [twist]
  rw [error,error,word_move,word_move,ht,← map_sub,q_move]

def units (u : L → Mat N) (hu : ∀ x, Un (u x)) (a : L) : UnitaryMatrix (Fintype.card N) :=
  ⟨move (u a),by rw [← move_star,← map_mul,(hu a).left,map_one],
    by rw [← move_star,← map_mul,(hu a).right,map_one]⟩

theorem yes [Nonempty N] (l : File L) (u : L → Mat N) (h : Satisfies l u 0) :
    Yes (Words.compile (read l) (law l)) := by
  haveI : NeZero (Fintype.card N) := ⟨Fintype.card_pos.ne'⟩
  apply Words.complete _ _ (units u h.1)
  refine sum_eq_zero fun i _ => ?_
  have e : error u (read l i) = 0 := by
    rcases read_mem l i with he|he
    · rw [he]
      simp [error,blank,Word.eval,twist]
    · exact le_antisymm (h.2 _ he) ((matrixTrace N).nn _)
  change _ * error (move ∘ u) (read l i) = _
  rw [error_move,e,mul_zero]

theorem each (l : File L) {d : ℕ} (u : L → UnitaryMatrix d) {z : ℝ}
    (low : Words.mean (read l) (law l) u ≤ z) :
    Satisfies l (Chain.mat u) ((full l).length * z) := by
  refine ⟨fun a => ⟨(u a).prop.1,(u a).prop.2⟩,fun e he => ?_⟩
  obtain ⟨i,rfl⟩ := occurs l he
  have hl : (law l).μ i * Chain.equalityLoss (read l i) u ≤ Words.mean (read l) (law l) u :=
    single_le_sum (f:=fun i => (law l).μ i * Chain.equalityLoss (read l i) u)
      (fun j _ => mul_nonneg ((law l).nn j) ((matrixTrace _).nn _)) (mem_univ i)
  have h := hl.trans low
  change 1 / ((full l).length:ℝ) * error (Chain.mat u) (read l i) ≤ z at h
  have hp : 0 < ((full l).length:ℝ) := by simp [full]; positivity
  rwa [one_div,inv_mul_le_iff₀ hp] at h

end FiniteModules.Packet
