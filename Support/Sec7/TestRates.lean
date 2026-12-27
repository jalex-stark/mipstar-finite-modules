import Support.Sec7.Outcome
import Support.Sec7.Simultaneous

/-! The number of instances of each tuple test is allowed to grow.
Only the original matrix errors are summed over those instances. -/
noncomputable section
namespace Sec7.Outcome
open Finset Filter Topology TestBridge Counting
open BinTransport (letters)
variable {ι Λ : Type*} {V C B D S : Type} {X : ι → Type} {Y : ι → D → Type}
    [Add V] [Fintype Λ] [Fintype V] [Fintype C] [Fintype B] [Fintype D]
    [∀ i, Fintype (X i)] [∀ i d, Fintype (Y i d)]
    {m : ι → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {f : Filter ι} {k : ι → ℕ} {e r : ι → ℝ}
local notation "M" i => Matrix (m i) (m i) ℂ
local notation "T" i => matrixTrace (m i)

theorem rel_zero (rel : Λ → List (S ⊕ S)) (u : ∀ i, S → M i) (hr : Tendsto r f (𝓝 0))
    (he : ∀ l, Tendsto (fun i => (T i).Q (word (letters (u i)) (rel l) - 1)) f (𝓝 0)) :
    Tendsto (fun i => relError rel (T i) (u i) (r i)) f (𝓝 0) := by
  have h (l : Λ) : Tendsto (fun i => relBudget (T i) (letters (u i)) (r i) rel l)
      f (𝓝 0) := by
    simpa only [relBudget, mul_zero, zero_add] using
      (hr.const_mul (2 * ((rel l).length : ℝ)^2)).add ((he l).const_mul 8)
  simpa only [relError, sum_const_zero, mul_zero] using
    (tendsto_finset_sum univ (fun l _ => h l)).const_mul 16

def chargeArity : Tuple.Index V C B D → ℝ
  | .inl _ => 8 * (Slot.loss 1 + Slot.loss 2)
  | .inr (.inl _) => 8 * (Slot.loss 3 + Slot.loss 1)
  | .inr (.inr (.inl _)) => 8 * (Slot.loss 3 + Slot.loss 1)
  | .inr (.inr (.inr _)) => 8 * (Slot.loss 3 + Slot.loss 2)

theorem tuple_zero (F : ∀ i, Tuple.Data V C B D (X i) (S ⊕ S) (Y i))
    (W : ∀ i, X i × V → M i) (u : ∀ i, S → M i) (hr : Tendsto r f (𝓝 0))
    (p : ℕ) (hp : ∀ i j, Fintype.card (Tuple.Instances (X i) (Y i)
      (j : Tuple.Index V C B D)) ≤ k i ^ p)
    (he : Smooth.Rapid f k e) (hn : ∀ i, 0 ≤ e i)
    (tests : ∀ i j x, (T i).Q
      (matrix (W i) (letters (u i)) (Tuple.lhs (F i) j) x -
       matrix (W i) (letters (u i)) (Tuple.rhs (F i) j) x) ≤ e i) :
    Tendsto (fun i => tupleError (F i) (T i) (W i) (u i) (r i)) f (𝓝 0) := by
  have h (j : Tuple.Index V C B D) : Tendsto (fun i =>
      budget (T i) (W i) (letters (u i)) (r i) (Tuple.lhs (F i) j) (Tuple.rhs (F i) j))
      f (𝓝 0) := by
    have ha (i : ι) :
        8 * (Slot.loss (arity (Tuple.lhs (F i) j)) + Slot.loss (arity (Tuple.rhs (F i) j)))
          = chargeArity j := by
      rcases j with ⟨a,b⟩ | ⟨a,b⟩ | a | a <;> rfl
    have hb := MatrixHeat.total_small (fun i x => (T i).Q
      (matrix (W i) (letters (u i)) (Tuple.lhs (F i) j) x -
       matrix (W i) (letters (u i)) (Tuple.rhs (F i) j) x)) he hn p
      (fun i => hp i j) (fun i x => ⟨(T i).nn _, tests i j x⟩)
    simp only [budget, ha]
    simpa only [mul_zero, zero_add] using
      ((hr.const_mul 8).add (hr.const_mul (chargeArity j))).add (hb.const_mul 4)
  simpa only [tupleError, sum_const_zero, mul_zero] using
    (tendsto_finset_sum univ (fun j _ => h j)).const_mul 2

end Sec7.Outcome
