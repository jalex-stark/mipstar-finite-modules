import Support.WireSampler
/-! A uniform gap transfer with one assignment for all equations. -/
noncomputable section
namespace Wire
open Finset Joint Gadget MIPStar.Connes.AltPort
variable {E L : Type} [Fintype E] (q : E → Equation L) (w : Law E)

def Hard (δ : ℝ) := ∀ (n : ℕ), 0 < n → ∀ u : L → UnitaryMatrix n,
  δ ≤ ∑ e, w.μ e * Chain.loss (q e) u

theorem budget {η ε : ℝ} (pos : 0 < η) (he : 0 ≤ ε)
    (h : ∀ (s : Shape) (d : ℕ) (p : (test s).Loc → Row d),
      (test s).cost p ≤ η → localLoss s p ≤ ε)
    {d : ℕ} (r : Ask q → Row d) :
    η * ((∑ e, w.μ e * Chain.loss (q e) (global q r)) - ε) ≤
      4 * ∑ e, w.μ e * bill q r e := by
  rw [show (∑ e, w.μ e * Chain.loss (q e) (global q r)) - ε =
      ∑ e, w.μ e * (Chain.loss (q e) (global q r) - ε) by
        simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,w.total,one_mul],
      Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm η,mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (w.nn e)
  by_cases small : bill q r e ≤ η
  · have g := h (shape (q e)) d (r ∘ wire q e) small
    rw [consistent] at g
    exact (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr g)).trans
      (mul_nonneg (by norm_num) ((patch q e).nn _))
  · have le := (sub_le_self (Chain.loss (q e) (global q r)) he).trans (Chain.loss_le _ _)
    exact (mul_le_mul_of_nonneg_left le pos.le).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_of_not_ge small) (by norm_num))

theorem transfer {δ : ℝ} (hd : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {E L : Type} [Fintype E] (q : E → Equation L) (w : Law E),
      Hard q w δ → Play.Lower (game q w) τ := by
  obtain ⟨η,pos,h⟩ := uniform (half_pos hd)
  refine ⟨η * δ / 8,by positivity,?_⟩
  intro E L _ q w low d hd' W b hW hb
  let r : Ask q → Row d := fun p =>
    ⟨Play.read W p,b p,(hb p).1,fun a => hW (p,a),(hb p).2⟩
  change _ ≤ Play.tracialLoss (game q w) (fun i => (r i.1).W i.2) (fun p => (r p).b)
  rw [collect]
  have a₁ := budget q w pos (half_pos hd).le h r
  have a₂ := mul_le_mul_of_nonneg_left (low d hd' (global q r)) pos.le
  linarith only [a₁,a₂]

end Wire
