import Support.PlayWeight
import Support.SliceRank

/-! Pass all Boolean functions of each answer through one spectral cut. -/
noncomputable section
namespace Play
open Matrix Finset MIPStar.Connes.AltPort
open scoped Matrix.Norms.Frobenius Classical
variable {d k n : ℕ} {Q A Ω : Type} [Fintype A] [Fintype Ω]

def PVM.sign (p : PVM A (Fin d)) (f : A → Bool) : UnitaryMatrix d :=
  ⟨p.obs f,(p.unitary_obs f).left,(p.unitary_obs f).right⟩

variable (G : Game Q A Ω) (s : Strategy Q A (Fin d) (Fin k))

def Strategy.first (i : Index Q A) := (s.alice i.1).sign i.2
def Strategy.other (i : Index Q A) := (s.bob i.1).sign i.2

def penalty (A : Type) [Fintype A] (t : ℝ) :=
  Real.sqrt (192 * Game.count A ^ 2 * t) + 24 * t

def localError (F : Matrix (Fin d) (Fin n) ℂ) (W : Index Q A → UnitaryMatrix n) (q : Q) :=
  ∑ f, rectHSNorm n (s.U (q,f) * F - F * (W (q,f)).val)^2

def budget (F : Matrix (Fin d) (Fin n) ℂ) (W : Index Q A → UnitaryMatrix n) (w : Ω) :=
  localError s F W (G.l w).1 + localError s F W (G.r w).1 +
    rectHSNorm n (G.Z s w * F)^2

theorem cut [Fintype Q] :
    ∃ n : ℕ, 0 < n ∧ n ≤ s.T.rank ∧ ∃ F : Matrix (Fin d) (Fin n) ℂ, Fᴴ * F = 1 ∧
      ∃ W : Index Q A → UnitaryMatrix n, (∀ i, (W i).val.IsHermitian) ∧
      ∑ w, G.μ w * budget G s F W w ≤ penalty A (G.loss s) := by
  have hT : rectHSNorm 1 s.T = 1 := by simp [rectHSNorm,s.norm]
  have hU (i) : (s.first i).val.IsHermitian := (s.alice i.1).adj_obs i.2
  obtain ⟨n,hn,le,F,hF,W,hW,h⟩ := Slice.round_rank s.T s.first s.other (G.Z s) G.freq G.μ
    hT hU G.freq_nn G.nn
  refine ⟨n,hn,le,F,hF,W,hW,?_⟩
  rw [G.weights] at h
  simp only [budget, mul_add, sum_add_distrib]
  simp only [mul_add, sum_add_distrib] at h
  refine h.trans ?_
  have e (α β : Type) [Fintype α] [Fintype β] (T : Matrix α β ℂ) :
      rectHSNorm 1 T = ‖T‖ := by simp [rectHSNorm]
  simp_rw [e]
  exact add_le_add (G.mirrors s) (G.residual s)

end Play
