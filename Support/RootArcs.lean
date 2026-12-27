import Support.RootDecode
import Support.RootCounting

/-! All semilinear arrows of a directed cycle, including the optional
row pointing into the first block. No pair contains opposite arrows. -/
noncomputable section
namespace RootCycle.Layout
open RootSOS RootFrob Improve.Bit.Canonical Sec5.Linearize
variable {m k : ℕ} {V E K Y O : Type} {p : Fin m → Prop} [Field K] [Algebra (ZMod 2) K]
  (g : Layout V E k p) (eqs : O → List Y × Option (List Y))
  (b : Module.Basis (Fin k) (ZMod 2) K)

def first : Unit ↪ Fin k where
  toFun _ := ⟨0,by have := g.degree; omega⟩
  inj' := fun _ _ _ => Subsingleton.elim _ _

def axis : Labels V E Y K → K → Mat m (Presented eqs)
  | (.inl v,s,σ) => arrow b (g.apart _ _ (g.step v)) (Function.Embedding.refl _) (coeff eqs s) σ
  | (.inr e,s,σ) => arrow b (g.extra e g.start) g.first (coeff eqs s) σ

lemma addition (i : Labels V E Y K) : Axis (g.axis eqs b i) := by
  rcases i with ⟨v|e,s,σ⟩
  · exact additive b (g.apart _ _ (g.step v)) (Function.Embedding.refl _) (coeff eqs s) σ
  · exact additive b (g.extra e g.start) g.first (coeff eqs s) σ

lemma branch (e : E) (v : V) (s t : Option Y) (σ τ : Aut K) :
    Compatible (g.axis eqs b (.inr e,s,σ)) (g.axis eqs b (.inl v,t,τ)) := by
  by_cases h : g.start = v
  · subst v
    exact consecutive b (g.extra e g.start) (g.apart _ _ (g.step g.start))
      (g.extra e _) g.first (coeff eqs s) (coeff eqs t) σ τ
  · exact RootCycle.disjoint b (g.extra e g.start) (g.apart _ _ (g.step v))
      (g.apart _ _ h) (fun a c => (g.extra e _ c a).symm) g.first
      (Function.Embedding.refl _) (coeff eqs s) (coeff eqs t) σ τ

theorem pairs (i j : Labels V E Y K) : Compatible (g.axis eqs b i) (g.axis eqs b j) := by
  rcases i with ⟨v|e,s,σ⟩ <;> rcases j with ⟨w|d,t,τ⟩
  · by_cases h : g.rot v = w
    · subst w
      exact consecutive b (g.apart _ _ (g.step v)) (g.apart _ _ (g.step (g.rot v)))
        (g.apart _ _ (g.twice v)) (Function.Embedding.refl _) (coeff eqs s) (coeff eqs t) σ τ
    by_cases l : g.rot w = v
    · subst v
      exact swap (consecutive b (g.apart _ _ (g.step w)) (g.apart _ _ (g.step (g.rot w)))
        (g.apart _ _ (g.twice w)) (Function.Embedding.refl _) (coeff eqs t) (coeff eqs s) τ σ)
    exact RootCycle.disjoint b (g.apart _ _ (g.step v)) (g.apart _ _ (g.step w))
      (g.apart _ _ h) (g.apart _ _ l) (Function.Embedding.refl _) (Function.Embedding.refl _)
      (coeff eqs s) (coeff eqs t) σ τ
  · exact swap (g.branch eqs b d v t s τ σ)
  · exact g.branch eqs b e w s t σ τ
  · exact RootCycle.disjoint b (g.extra e g.start) (g.extra d g.start)
      (fun a c => (g.extra d _ c a).symm) (fun a c => (g.extra e _ c a).symm)
      g.first g.first (coeff eqs s) (coeff eqs t) σ τ

end RootCycle.Layout
