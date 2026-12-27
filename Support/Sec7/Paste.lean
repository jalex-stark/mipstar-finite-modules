import Support.Sec7.Across
import Support.Sec7.Counting

/-!
# Expansion on the actual global fibers after pasting

A nonempty label identifies one of the partition pieces in its bin. Pull a
subset back through the embedding of that bin. Both the complement inside
the piece and every generator symmetric difference keep their cardinalities.
-/

noncomputable section
open Finset
namespace Sec7.Paste
open Across

variable {I S α : Type*} {A : I → Type*}

private theorem displacement_image {B : Type*} [DecidableEq B] [DecidableEq α]
    (f : B → α) (hf : Function.Injective f) (p : Equiv.Perm B) (q : Equiv.Perm α)
    (equiv : ∀ x, q (f x) = f (p x)) (V : Finset B) :
    Complete.displacement q (V.image f) = Complete.displacement p V := by
  have eq : (V.image f).image q = (V.image p).image f := by
    rw [image_image, image_image]
    exact image_congr fun x _ => equiv x
  rw [Complete.displacement, Complete.displacement, eq,
    ← image_symmDiff _ _ hf, card_image_of_injective _ hf]

variable [Fintype I] [DecidableEq I] [Fintype S] [Fintype α] [DecidableEq α]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Quantitative expansion on every nonempty eligible fiber of the global
piece map, with the same constants as on the local subsets. -/
theorem expansion (e : α ≃ Σ i, A i) (P bad : ∀ i, Finset (Finset (A i)))
    (hp : ∀ i, Peel.Partitions univ (P i)) (τ : ∀ i, S → Equiv.Perm (A i))
    (h ξ : ℝ)
    (localExpansion : ∀ i, ∀ Y ∈ P i, Y ∉ bad i → ∀ T ⊆ Y,
      (h / 2) * (min T.card (Y \ T).card : ℕ) / Y.card - ξ ≤
        (∑ s, Complete.displacement (τ i s) T) / Y.card) :
    ∀ j, j ∉ univ.sigma bad → (Counting.fiber (label e P) j).Nonempty →
      ∀ T ⊆ Counting.fiber (label e P) j,
        (h / 2) * (min T.card ((Counting.fiber (label e P) j) \ T).card : ℕ) /
          (Counting.fiber (label e P) j).card - ξ ≤
        (∑ s, Complete.displacement (glue e τ s) T) /
          (Counting.fiber (label e P) j).card := by
  intro j hj hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨⟨i,x⟩,rfl⟩ := e.symm.surjective a
  have hx : x ∈ (P i).biUnion id := by rw [(hp i).1]; exact mem_univ _
  obtain ⟨Y,hY,hxY⟩ := mem_biUnion.mp hx
  let f := fun y : A i => e.symm ⟨i,y⟩
  have hf : Function.Injective f := by
    intro y z h
    simpa using e.symm.injective h
  have he : Counting.fiber (label e P) ⟨i,Y⟩ = Y.image f :=
    Across.fiber e P hp i Y hY
  have ha' : e.symm ⟨i,x⟩ ∈ Counting.fiber (label e P) ⟨i,Y⟩ := by
    rw [he]
    exact mem_image.mpr ⟨x,hxY,rfl⟩
  have hlabel : j = ⟨i,Y⟩ :=
    ((Counting.mem_fiber _ _ _).mp ha).symm.trans ((Counting.mem_fiber _ _ _).mp ha')
  subst j
  have good : Y ∉ bad i := fun hy => hj (mem_sigma.mpr ⟨mem_univ _,hy⟩)
  rw [he]
  intro T hT
  let V := Y.filter fun y => f y ∈ T
  have pre : V.image f = T := by
    ext a
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hy).2
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hT h)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h⟩,rfl⟩
  have hd (s : S) : Complete.displacement (glue e τ s) (V.image f) =
      Complete.displacement (τ i s) V :=
    displacement_image f hf _ _ (glue_apply e τ s i) V
  rw [← pre, ← image_sdiff Y V hf]
  simp only [card_image_of_injective _ hf, hd]
  exact localExpansion i Y hY good V (filter_subset _ _)

end Sec7.Paste
