import Support.RootArcs
import Support.SosWideChart

/-! The ambient and stabilizer word bounds use the same construction.
The singleton row contributes letters but never a forbidden column. -/
noncomputable section
namespace RootCycle.Layout
open RootSOS RootFrob Improve.Bit.Canonical Sec5.Linearize RootWindow
variable {m k : ℕ} {V E K Y O T : Type} {p : Fin m → Prop} [Field K] [Algebra (ZMod 2) K]
  (g : Layout V E k p) (eqs : O → List Y × Option (List Y))
  (b : Module.Basis (Fin k) (ZMod 2) K)
  {x : T → Mat m (Presented eqs)}

theorem outgoing (c : Covers eqs p x 1) (j : Labels V E Y K × K) :
    Reaches x (k*k) (Function.uncurry (g.axis eqs b) j) := by
  rcases j with ⟨⟨v|e,s,σ⟩,a⟩
  · exact encode b (g.apart _ _ (g.step v)) (Function.Embedding.refl _) eqs c
      (g.allowed _) (by simp) s σ a
  · exact encode b (g.extra e g.start) g.first eqs c
      (g.allowed _) (by have := g.degree; simp; omega) s σ a

variable [Fintype K]
theorem reach : Covers eqs p (Function.uncurry (g.axis eqs b)) (64*k) := by
  apply g.routes
  · intro v a c s
    refine decode b (g.apart _ _ (g.step v)) (Function.Embedding.refl _)
      _ _ (fun σ z => ?_) a c
    exact Reaches.self (Function.uncurry (g.axis eqs b)) ((.inl v,s,σ),z)
  · intro e a c s
    refine decode b (g.extra e g.start) g.first _ _ (fun σ z => ?_) a c
    exact Reaches.self (Function.uncurry (g.axis eqs b)) ((.inr e,s,σ),z)

variable [Fintype V] [Fintype E] [Fintype Y] [Fintype T]
def wide (km : k ≤ m) (cnt : Fintype.card V + Fintype.card E ≤ 5)
    (big : 4*(5*(Fintype.card Y+1)*m)^2 ≤ Fintype.card K)
    (c : Covers eqs p x 1) (h : Supported eqs p x)
    (dst : (Fintype.card T : ℝ) ≤ RootScale.bound (Fintype.card Y) m) :
    WideChart x (RootScale.bound (Fintype.card Y) m) := by
  letI : Nonempty V := ⟨g.start⟩
  obtain ⟨u,v,w,z⟩ := bounds b km cnt big
  exact {
    A := Labels V E Y K
    K := K
    x := g.axis eqs b
    addition := g.addition eqs b
    pairs := fun i j _ => g.pairs eqs b i j
    L := 64*k
    M := k*k
    letters := fun t => by
      obtain ⟨i,j,ij,s,pj,e⟩ := h t
      rw [e]
      exact g.reach eqs b i j ij pj s
    axes := g.outgoing eqs b c
    src := u, dst := dst, left := v, right := w, large := z }

end RootCycle.Layout
