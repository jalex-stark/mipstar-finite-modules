import Support.PlayExtract

/-! Exact comparison solutions give perfect two-party strategies.
The state is normalized identity, and Bob uses the transpose convention. -/
noncomputable section
namespace Play
open Matrix Finset
open scoped Classical Matrix.Norms.Frobenius
variable {n Q A Ω : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype A] [Fintype Ω]

def bell (n : Type) [Fintype n] [DecidableEq n] : Mat n := ‖(1:Mat n)‖⁻¹ • (1:Mat n)

theorem bell_norm : ‖bell n‖ = 1 := by
  have h : ‖(1:Mat n)‖ ≠ 0 := norm_ne_zero_iff.mpr one_ne_zero
  rw [bell,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ h]

omit [Nonempty n] in
theorem bell_sync (p : PVM A n) : cost (bell n) p p Eq = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp [h,prob,bell,p.ortho _ _ h]

def honest (p : Q → PVM A n) : Strategy Q A n n where
  T := bell n
  norm := bell_norm
  alice := p
  bob := p

variable (G : Game Q A Ω) (p : Q → PVM A n)

def aligned (G : Game Q A Ω) (p : Q → PVM A n) :=
  ∀ w, (p (G.l w).1).obs (G.l w).2 = (p (G.r w).1).obs (G.r w).2

theorem perfect (h : aligned G p) : G.loss (honest p) = 0 := by
  refine sum_eq_zero fun w _ => ?_
  have a : G.disagree (honest p) w = 0 := by
    have he := compare (bell n) (p (G.l w).1) (p (G.r w).1) (G.l w).2 (G.r w).2
    rw [h w] at he
    have hc (x : Mat n) : x * bell n - bell n * x = 0 := by
      simp [bell]
    rw [hc,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  have b (i) : (honest p).sync i = 0 := bell_sync (p i)
  simp [Game.part,a,b]

end Play
