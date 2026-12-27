import Support.PlayPOVM

/-! The general finite-dimensional comparison game. The dimension of
the extracted tracial model is at most the Schmidt rank. -/
noncomputable section
namespace Play
open Matrix Finset MIPStar.Connes.AltPort
open scoped Classical

variable {n m Q A Ω : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Fintype A] [Fintype Ω] (G : Game Q A Ω)

def miss (p : A → A → ℝ) (R : A → A → Prop) :=
  ∑ a, ∑ b, if R a b then 0 else p a b

def score (p : Q → Q → A → A → ℝ) :=
  ∑ w, G.μ w * ((miss (p (G.l w).1 (G.l w).1) Eq + miss (p (G.r w).1 (G.r w).1) Eq +
    miss (p (G.l w).1 (G.r w).1) (fun a b => (G.l w).2 a = (G.r w).2 b)) / 3)

theorem score_eq (s : Strategy Q A n m) : score G s.joint = G.loss s := rfl

def State.loss (s : State Q A n m) (g : Game Q A Ω) := score g s.joint

theorem perfect_povm [Nonempty n] (p : Q → PVM A n) (h : aligned G p) :
    ∃ s : State Q A n n, s.loss G = 0 := by
  let s : State Q A n n := ⟨bell n,bell_norm,fun q => (p q).effects,fun q => (p q).effects⟩
  have e : s.joint = (honest p).joint := by
    funext q r a b
    exact (as_trace _ (p q) (p r) a b).symm
  refine ⟨s,?_⟩
  rw [State.loss,e,score_eq,perfect G p h]

variable [Nonempty A] (s : State Q A n m)
theorem State.valid : 0 ≤ s.loss G ∧ s.loss G ≤ 1 := by
  obtain ⟨t,ht,_⟩ := extension s
  unfold State.loss
  rw [← ht,score_eq]
  exact G.valid t

theorem extract_povm [Fintype Q] :
    ∃ d : ℕ, 0 < d ∧ d ≤ s.T.rank ∧
      ∃ (W : Index Q A → UnitaryMatrix d) (b : Q → ℝ),
      (∀ i, (W i).val.IsHermitian) ∧ (∀ q, ContextCost W q (b q)) ∧
      tracialLoss G W b ≤ 4 * penalty A (s.loss G) := by
  obtain ⟨t,ht,hr⟩ := extension s
  rw [State.loss,← ht,score_eq]
  obtain ⟨d,hd,le,h⟩ := extract_le G t
  exact ⟨d,hd,le.trans hr,h⟩

end Play
