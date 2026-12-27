import Support.RootArrow

/-! Each arrow supplies all individual entries in its rectangle using
at most k terms. Conversely, each term is a word of length at most k². -/
noncomputable section
namespace RootCycle
open RootSOS RootBlock Axial RootFrob RootColour Improve.Bit.Canonical Sec5.Linearize
variable {m k : ℕ} {K R I T Y O : Type} [Field K] [Algebra (ZMod 2) K]
  [Ring R] [Algebra (ZMod 2) R] [Fintype I]
  (b : Module.Basis (Fin k) (ZMod 2) K)
  {i : I ↪ Fin m} {j : Fin k ↪ Fin m} (h : ∀ a c, i a ≠ j c) (f : I ↪ Fin k)

theorem decode [Fintype K] [DecidableEq I] (x : T → Mat m R) (r : R)
    (has : ∀ σ t, Reaches x 1 (arrow b h f r σ t)) (a : I) (c : Fin k) :
    Reaches x k (tr (h a c) r) := by
  obtain ⟨w,hw⟩ := RootFrob.decompose b (Matrix.single (f a) c 1)
  have reach := Reaches.sum (x:=x) (m:=1) (blockRoot (R:=R) (up h)) (RootBlock.zero _)
    (RootBlock.add (up h)) (fun σ => tint f r (block b σ (w σ))) (fun σ => has σ (w σ))
  rw [card_eq b,mul_one,← map_sum,hw,RootColour.single,RootBlock.single] at reach
  exact reach

theorem encode (eqs : O → List Y × Option (List Y))
    {p : Fin m → Prop} {x : T → Mat m (Presented eqs)}
    (has : Covers eqs p x 1) (allows : ∀ c, p (j c)) (count : Fintype.card I ≤ k)
    (s : Option Y) (σ : Aut K) (t : K) :
    Reaches x (k*k) (arrow b h f (coeff eqs s) σ t) := by
  let r := coeff eqs s
  let X := tint f r (block b σ t)
  have e (q : I × Fin k) : Reaches x 1 (YesRead.root (up h q.1 q.2) (X q.1 q.2)) := by
    rcases RootColour.entry f r (block b σ t) q.1 q.2 with a|a
    · change X q.1 q.2 = 0 at a
      rw [a,show YesRead.root (up h q.1 q.2) (0 : Presented eqs) = 1 by
        exact Units.ext (YesRead.U_zero _ _)]
      exact Reaches.one _ _
    · change X q.1 q.2 = r at a
      rw [a]
      exact has _ _ (h q.1 q.2) (allows _) s
  change Reaches x (k*k) (blockRoot (up h) X)
  rw [product]
  refine (Reaches.prod _ _ e).mono ?_
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,mul_one]
  exact Nat.mul_le_mul_right _ count

end RootCycle
