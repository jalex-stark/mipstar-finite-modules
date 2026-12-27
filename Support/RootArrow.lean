import Support.RootColour
import Support.RootLayout
import Support.RootBlock

/-! Semilinear axes on one rectangular arrow. A field automorphism
in the second parameter is a permutation of the uniform walk. -/
noncomputable section
namespace RootCycle
open RootSOS RootBlock Axial RootFrob RootColour
variable {m k : ℕ} {K R I J : Type} [Field K] [Algebra (ZMod 2) K]
  [Ring R] [Algebra (ZMod 2) R] [Fintype I] [Fintype J]
  (b : Module.Basis (Fin k) (ZMod 2) K)
  {i : I ↪ Fin m} {j l : Fin k ↪ Fin m} {t : J ↪ Fin m}

def lift (i : I ↪ Fin m) := i.trans (frame m).e
omit [Fintype I] in
lemma up (h : ∀ a c, i a ≠ j c) (a c) : lift i a ≠ lift j c :=
  (frame m).e.injective.ne (h a c)

def arrow (h : ∀ a c, i a ≠ j c) (f : I ↪ Fin k) (r : R) (σ : Aut K) (x : K) :=
  blockRoot (up h) (tint f r (block b σ x))

lemma additive (h : ∀ a c, i a ≠ j c) (f : I ↪ Fin k) (r : R) (σ : Aut K) :
    Axis (arrow b h f r σ) := by
  intro a c
  rw [arrow,map_add,map_add,RootBlock.add]
  rfl

omit [Algebra (ZMod 2) K] in
lemma swap {G : Type} [Group G] {x y : K → G} (p : Compatible x y) : Compatible y x := by
  obtain ⟨σ,τ,h,g,e⟩ := p
  exact ⟨τ,σ,g,h,Axial.reverse e⟩

lemma disjoint (h : ∀ a c, i a ≠ j c) (e : ∀ a c, t a ≠ l c)
    (jt : ∀ a c, j a ≠ t c) (li : ∀ a c, l a ≠ i c)
    (f : I ↪ Fin k) (g : J ↪ Fin k) (r s : R) (σ τ : Aut K) :
    Compatible (arrow b h f r σ) (arrow b e g s τ) :=
  RootSOS.compatible (additive b h f r σ) (additive b e g s τ)
    (.inl fun _ _ => RootBlock.commute (up h) (up e)
      (fun a c => (frame m).e.injective.ne (jt a c))
      (fun a c => (frame m).e.injective.ne (li a c)) _ _)

lemma consecutive (h : ∀ a c, i a ≠ j c) (e : ∀ a c, j a ≠ l c)
    (d : ∀ a c, i a ≠ l c) (f : I ↪ Fin k) (r s : R) (σ τ : Aut K) :
    Compatible (arrow b h f r σ) (arrow b e (Function.Embedding.refl _) s τ) := by
  refine ⟨Equiv.refl _,σ.symm.toEquiv,additive b h f r σ,?_,.inr
    ⟨arrow b d f (r*s) (σ*τ),additive b d f (r*s) (σ*τ),?_,?_,?_⟩⟩
  · intro a c
    change arrow b e (Function.Embedding.refl _) s τ (σ.symm (a+c)) = _
    rw [map_add,additive b e (Function.Embedding.refl _) s τ]
    rfl
  · intro a c
    exact RootBlock.commute (up d) (up h) (fun a c => (up d c a).symm)
      (fun a c => (up h c a).symm) _ _
  · intro a c
    exact RootBlock.commute (up d) (up e) (fun a c => (up e c a).symm)
      (fun a c => (up d c a).symm) _ _
  · intro a c
    have r0 := RootBlock.commutator (up h) (up e) (up d)
      (tint f r (block b σ a)) (tint id s (block b τ (σ.symm c)))
    rw [RootColour.mul,block_mul,AlgEquiv.apply_symm_apply] at r0
    change _ = blockRoot (up d) (tint f (r*s) (block b (σ*τ) (a*c))) * _
    rw [← r0,YesRead.comm,← _root_.mul_inv_rev]
    exact (inv_mul_cancel_right _ _).symm

end RootCycle
