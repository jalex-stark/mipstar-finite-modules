import Support.PlayGeneral

/-! Inactive equations put no restriction on the honest measurements. -/
noncomputable section
namespace Play
open Matrix Finset
open scoped Classical Matrix.Norms.Frobenius
variable {n Q A Ω : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype A] [Fintype Ω]
variable (G : Game Q A Ω) (p : Q → PVM A n)

def onSupport (G : Game Q A Ω) (p : Q → PVM A n) :=
  ∀ w, G.μ w ≠ 0 → (p (G.l w).1).obs (G.l w).2 = (p (G.r w).1).obs (G.r w).2

theorem perfect_active (h : onSupport G p) : G.loss (honest p) = 0 := by
  refine sum_eq_zero fun w _ => ?_
  by_cases hw : G.μ w = 0
  · rw [hw,zero_mul]
  have a : G.disagree (honest p) w = 0 := by
    have he := compare (bell n) (p (G.l w).1) (p (G.r w).1) (G.l w).2 (G.r w).2
    rw [h w hw] at he
    have hc (x : Mat n) : x * bell n - bell n * x = 0 := by
      simp [bell]
    rw [hc,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  have b (i) : (honest p).sync i = 0 := bell_sync (p i)
  simp [Game.part,a,b]

theorem active_povm (h : onSupport G p) :
    ∃ s : State Q A n n, s.loss G = 0 := by
  let s : State Q A n n := ⟨bell n,bell_norm,fun q => (p q).effects,fun q => (p q).effects⟩
  have e : s.joint = (honest p).joint := by
    funext q r a b
    exact (as_trace _ (p q) (p r) a b).symm
  refine ⟨s,?_⟩
  rw [State.loss,e,score_eq,perfect_active G p h]


end Play
