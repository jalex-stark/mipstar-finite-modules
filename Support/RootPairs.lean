import Support.RootWindow

/-! A finite field permits retaining all its addition and Heisenberg laws
at once. The central subgroup has a canonical commutator word. -/
noncomputable section
namespace RootWindow
open Sec7 Filter RootSOS Axial
open scoped Classical
variable {S Ω G K : Type} [Group G] [Field K] [Fintype K]
    {r : Ω → List (S ⊕ S)} {f : FreeGroup S →* G}
    {x y : K → FreeGroup S}

lemma axis (full : Full f r) (h : Axis (f ∘ x)) :
    ∀ᶠ s : Finset Ω in atTop, Axis (π r s ∘ x) := by
  unfold Axis
  simp only [Function.comp_apply,← map_mul]
  exact eventually_all.mpr fun a => eventually_all.mpr fun b =>
    equal full (by rw [map_mul]; exact h a b)

lemma pair (full : Full f r) (h : Pair (f ∘ x) (f ∘ y)) :
    ∀ᶠ s : Finset Ω in atTop, Pair (π r s ∘ x) (π r s ∘ y) := by
  let z := Axial.center x y
  have c : Axial.center (f ∘ x) (f ∘ y) = f ∘ z := by
    ext a
    simp only [z,Axial.center,YesRead.comm,Function.comp_apply,map_mul,map_inv]
  have p := Axial.central_word h
  rw [c] at p
  obtain ⟨ad,l,u,e⟩ := p
  simp only [Function.comp_apply,← map_mul] at l u e
  have l' := eventually_all.mpr fun a => eventually_all.mpr fun b => equal full (l a b)
  have u' := eventually_all.mpr fun a => eventually_all.mpr fun b => equal full (u a b)
  have e' := eventually_all.mpr fun a => eventually_all.mpr fun b => equal full (e a b)
  filter_upwards [axis full (x:=z) ad,l',u',e'] with s ha hl hu he
  simp only [map_mul] at hl hu he
  exact .inr ⟨π r s ∘ z,ha,hl,hu,he⟩

lemma compatible (full : Full f r) (h : Compatible (f ∘ x) (f ∘ y)) :
    ∀ᶠ s : Finset Ω in atTop, Compatible (π r s ∘ x) (π r s ∘ y) := by
  obtain ⟨σ,τ,a,b,p⟩ := h
  filter_upwards [axis (x:=x ∘ σ) full a,axis (x:=y ∘ τ) full b,
    pair (x:=x ∘ σ) (y:=y ∘ τ) full p] with s A B P
  exact ⟨σ,τ,A,B,P⟩

lemma reach {I : Type} (full : Full f r) {L : ℕ} {u : I → FreeGroup S} {v : FreeGroup S}
    (h : Reaches (f ∘ u) L (f v)) :
    ∀ᶠ s : Finset Ω in atTop, Reaches (π r s ∘ u) L (π r s v) := by
  obtain ⟨p,hp,e⟩ := h
  have q : f (p.map u).prod = f v := by rw [map_list_prod,List.map_map,e]
  filter_upwards [equal full q] with s eq
  rw [map_list_prod,List.map_map] at eq
  exact ⟨p,hp,eq⟩

end RootWindow
