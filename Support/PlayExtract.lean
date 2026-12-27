import Support.PlayLocal
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Tracial soundness of the comparison game. One sign is used globally
for every predicate of every question, irrespective of the number
of its occurrences. The modulus is independent of the question count.
-/
noncomputable section
namespace Play
open Matrix Finset MIPStar.Connes.AltPort
open scoped Classical
variable {d k n : ℕ} {Q A Ω : Type} [Fintype A] [Fintype Ω]
    (G : Game Q A Ω) (s : Strategy Q A (Fin d) (Fin k))
    (F : Matrix (Fin d) (Fin n) ℂ) (W : Index Q A → UnitaryMatrix n)

def mismatch (w : Ω) := (Sec7.matrixTrace (Fin n)).Q
    ((W (G.l w)).val - (W (G.r w)).val)

theorem tri {X Y : Type} [Fintype X] [Fintype Y] (a b c : Matrix X Y ℂ) :
    rectHSNorm n (a + b + c)^2 ≤ 3 * (rectHSNorm n a ^ 2 + rectHSNorm n b ^ 2 +
      rectHSNorm n c ^ 2) := by
  have h := (rectHSNorm_add_le n (a+b) c).trans
    (add_le_add_left (rectHSNorm_add_le n a b) _)
  refine (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h 2).trans ?_
  linarith only [sq_nonneg (rectHSNorm n a - rectHSNorm n b),
    sq_nonneg (rectHSNorm n b - rectHSNorm n c),sq_nonneg (rectHSNorm n a - rectHSNorm n c)]

theorem one (i : Index Q A) :
    rectHSNorm n (s.U i * F - F * (W i).val)^2 ≤ localError s F W i.1 := by
  exact single_le_sum (s:=univ) (f:=fun f =>
    rectHSNorm n (s.U (i.1,f) * F - F * (W (i.1,f)).val)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i.2)

theorem mismatch_le (hF : Fᴴ * F = 1) (w : Ω) : mismatch G W w ≤ 3 * budget G s F W w := by
  let i := G.l w
  let j := G.r w
  have e : F * ((W i).val - (W j).val) =
      (F * (W i).val - s.U i * F) + (s.U j * F - F * (W j).val) + G.Z s w * F := by
    change _ = _ + (s.U i - s.U j) * F
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  change (Sec7.matrixTrace (Fin n)).Q ((W i).val - (W j).val) ≤ _
  rw [← Slice.normalized,← rectHSNorm_frame_mul n hF,e]
  refine (tri _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [rectHSNorm_sub_comm n (F * (W i).val)]
  exact add_le_add (add_le_add (one s F W i) (one s F W j)) le_rfl

def tracialLoss (b : Q → ℝ) :=
  ∑ w, G.μ w * (b (G.l w).1 + b (G.r w).1 + mismatch G W w)

theorem extract_le [Fintype Q] :
    ∃ n : ℕ, 0 < n ∧ n ≤ s.T.rank ∧ ∃ (W : Index Q A → UnitaryMatrix n) (b : Q → ℝ),
      (∀ i, (W i).val.IsHermitian) ∧ (∀ q, ContextCost W q (b q)) ∧
      tracialLoss G W b ≤ 4 * penalty A (G.loss s) := by
  obtain ⟨n,hn,le,F,hF,W,hW,h⟩ := cut G s
  refine ⟨n,hn,le,W,localError s F W,hW,fun q => context s q F hF W,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  rw [tracialLoss,Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (G.nn w)
  have e := mismatch_le G s F W hF w
  unfold budget at *
  linarith only [e,sq_nonneg (rectHSNorm n (G.Z s w * F))]

theorem extract [Fintype Q] :
    ∃ n : ℕ, 0 < n ∧ ∃ (W : Index Q A → UnitaryMatrix n) (b : Q → ℝ),
      (∀ i, (W i).val.IsHermitian) ∧ (∀ q, ContextCost W q (b q)) ∧
      tracialLoss G W b ≤ 4 * penalty A (G.loss s) := by
  obtain ⟨n,hn,_,h⟩ := extract_le G s
  exact ⟨n,hn,h⟩

end Play
