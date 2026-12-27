import FiniteModules.Published
import Support.Sec7.Prepared

/-! Transfer finite presentation to an arbitrary fixed finite generating
alphabet. The relation family is expressed using literal signed lists. -/
noncomputable section
namespace FiniteModules.Present
open Sec7

variable {I J G H : Type} [Group G] [Group H]

lemma raw_onto : Function.Surjective (Cells.raw (S := I)) := by
  rintro ⟨l⟩
  change ∃ w, Cells.raw w = FreeGroup.mk l
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨i,_ | _⟩ := x
    · exact ⟨.inr i :: w, by rw [Cells.raw,hw]; rfl⟩
    · exact ⟨.inl i :: w, by rw [Cells.raw,hw]; rfl⟩

theorem enumerate (R : Set (FreeGroup I)) (hR : R.Finite) :
    ∃ (l : ℕ) (rel : Fin l → List (I ⊕ I)), Prepared.presentation rel = R := by
  letI := hR.fintype
  let e := (Fintype.equivFin R).symm
  choose spell hs using (raw_onto (I := I))
  refine ⟨_,fun i => spell (e i).val,?_⟩
  ext g
  constructor
  · rintro ⟨i,rfl⟩
    dsimp only
    rw [hs]
    exact (e i).property
  · intro hg
    exact ⟨e.symm ⟨g,hg⟩, by simp [hs]⟩

lemma lift_comp (f : I → G) (φ : G →* H) (w : FreeGroup I) :
    φ (FreeGroup.lift f w) = FreeGroup.lift (fun i => φ (f i)) w := by
  exact FreeGroup.lift_unique (φ.comp (FreeGroup.lift f)) (by simp)

def Holds (f : I → G) (R : Set (FreeGroup I)) : Prop :=
  ∀ w ∈ R, FreeGroup.lift f w = 1

theorem descends {f : I → G} {R : Set (FreeGroup I)} (h : Holds f R)
    (φ : G →* H) : Holds (fun i => φ (f i)) R := by
  intro w hw
  rw [← lift_comp, h w hw, map_one]

theorem canonical (R : Set (FreeGroup I)) :
    Holds (PresentedGroup.of (rels := R)) R := by
  intro w hw
  have : PresentedGroup.mk R w = FreeGroup.lift (PresentedGroup.of (rels := R)) w :=
    FreeGroup.lift_unique (PresentedGroup.mk R) (fun _ => rfl)
  rw [← this]
  exact PresentedGroup.one_of_mem hw

theorem relabel [Finite I] (s : I → G) (fp : Published.groupFP G)
    (gen : Subgroup.closure (Set.range s) = ⊤) :
    ∃ R : Set (FreeGroup I), R.Finite ∧ Holds s R ∧
      ∀ (K : Type) [Group K] (t : I → K), Holds t R →
        ∃ φ : G →* K, ∀ i, φ (s i) = t i := by
  obtain ⟨n,l,r,⟨e⟩⟩ := fp
  have hs : Function.Surjective (FreeGroup.lift s) :=
    MonoidHom.range_eq_top.mp ((FreeGroup.range_lift_eq_closure (f := s)).trans gen)
  let π := (e.toMonoidHom).comp (PresentedGroup.mk (Set.range r))
  have hπ : Function.Surjective π :=
    e.surjective.comp (PresentedGroup.mk_surjective _)
  choose p hp using fun j : Fin n => hs (π (FreeGroup.of j))
  choose v hv using fun i : I => hπ (s i)
  let R₀ := Set.range (fun j => FreeGroup.lift p (r j))
  let R₁ := Set.range (fun i => FreeGroup.lift p (v i) * (FreeGroup.of i)⁻¹)
  have lift_p (w) : FreeGroup.lift s (FreeGroup.lift p w) = π w := by
    have h : (FreeGroup.lift s).comp (FreeGroup.lift p) = π := by
      ext j
      simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
      exact hp j
    exact DFunLike.congr_fun h w
  refine ⟨R₀ ∪ R₁,(Set.finite_range _).union (Set.finite_range _),?_,?_⟩
  · rintro w (⟨j,rfl⟩ | ⟨i,rfl⟩)
    · rw [lift_p]
      change e (PresentedGroup.mk (Set.range r) (r j)) = 1
      rw [PresentedGroup.one_of_mem (Set.mem_range_self j),map_one]
    · rw [map_mul,lift_p,hv,map_inv,FreeGroup.lift_apply_of,mul_inv_cancel]
  · intro K _ t ht
    let u := fun j => FreeGroup.lift t (p j)
    have hu : Holds u (Set.range r) := by
      rintro _ ⟨j,rfl⟩
      rw [show FreeGroup.lift u (r j) = FreeGroup.lift t (FreeGroup.lift p (r j)) from
        (lift_comp p _ _).symm]
      exact ht _ (.inl ⟨j,rfl⟩)
    let g := PresentedGroup.toGroup (f := u) (rels := Set.range r) hu
    have hg (w) : g (PresentedGroup.mk (Set.range r) w) = FreeGroup.lift u w :=
      FreeGroup.lift_unique (f := u) (g.comp (PresentedGroup.mk _))
        (fun _ => PresentedGroup.toGroup.of hu)
    refine ⟨g.comp e.symm.toMonoidHom,fun i => ?_⟩
    have hi := ht _ (show FreeGroup.lift p (v i) * (FreeGroup.of i)⁻¹ ∈ R₀ ∪ R₁ from
      .inr ⟨i,rfl⟩)
    rw [map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one] at hi
    rw [← hv i]
    change g (e.symm (e (PresentedGroup.mk (Set.range r) (v i)))) = _
    rw [e.symm_apply_apply,hg]
    exact (lift_comp p (FreeGroup.lift t) _).symm.trans hi

end FiniteModules.Present
