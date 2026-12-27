import FiniteModules.Realization

/-! All true signed words in the padded elementary matrices. The quotient
is used only for its action on tables. The actual finite checks will be
subsets of these words, so they hold in every coefficient image. -/
noncomputable section
namespace FiniteModules.TrueRows
open Sec7 Sec5.Linearize Improve.Bit Improve.Bit.Canonical
open Blocks

variable {S O Λ R : Type} {m l : ℕ} (eqs : O → List S × Option (List S))

abbrev standard (m : ℕ) := ambient (RingHom.id (Presented eqs)) m
abbrev RowSet (m : ℕ) :=
  {w : List (Symbols m S) // FreeGroup.lift (standard eqs m) (Cells.raw w) = 1}

def rows (m : ℕ) (i : RowSet eqs m) := i.val

theorem full (w : FreeGroup (Letter m S)) (hw : FreeGroup.lift (standard eqs m) w = 1) :
    w ∈ Prepared.presentation (rows eqs m) := by
  obtain ⟨v,rfl⟩ := Present.raw_onto w
  exact ⟨⟨v,hw⟩,rfl⟩

lemma included (p : Letter m S) :
    includeTop (Elementary.letter m (RingHom.id (Presented eqs)) p) = standard eqs m p :=
  includeTop_t p.1.property _

theorem factors {I G H : Type} [Group G] [Group H] (f : I → G)
    (gen : Subgroup.closure (Set.range f) = ⊤) (u : FreeGroup I →* H)
    (kernel : ∀ w, FreeGroup.lift f w = 1 → u w = 1) :
    ∃ φ : G →* H, ∀ i, φ (f i) = u (FreeGroup.of i) := by
  have surj : Function.Surjective (FreeGroup.lift f) :=
    MonoidHom.range_eq_top.mp ((FreeGroup.range_lift_eq_closure (f := f)).trans gen)
  choose p hp using surj
  have h : (FreeGroup.lift f).ker ≤ u.ker := fun w hw => kernel w hw
  refine ⟨(FreeGroup.lift f).liftOfRightInverseAux p hp u h,fun i => ?_⟩
  simpa only [FreeGroup.lift_apply_of] using
    (FreeGroup.lift f).liftOfRightInverseAux_comp_apply p hp u h (FreeGroup.of i)

theorem named (hm : 4 ≤ m) :
    ∃ L : System m (Presented eqs) (GroupOf (rows eqs m)), Named L := by
  let T := Elementary.system (RingHom.id (Presented eqs)) hm
  obtain ⟨φ,hφ⟩ := Roots.extend T
  have e (i : Letter m S) :
      includeTop (φ (Roots.letter eqs m i)) = standard eqs m i := by
    unfold Roots.letter
    rw [hφ _ _ i.1.property]
    exact included eqs i
  let π := PresentedGroup.mk (Prepared.presentation (rows eqs m))
  have sub (w) (hw : FreeGroup.lift (Roots.letter eqs m) w = 1) : π w = 1 := by
    apply PresentedGroup.one_of_mem
    apply full
    rw [← funext e,← Present.lift_comp,← Present.lift_comp,hw,map_one,map_one]
  obtain ⟨ψ,hψ⟩ := factors _ (Roots.generates eqs hm) π sub
  exact ⟨Roots.push (Roots.system (Presented eqs) hm) ψ,fun i => (hψ i).symm⟩

theorem table (m : ℕ) :
    BinaryTable.extra m S ⊆ Prepared.presentation (rows eqs m) := by
  have tab : BinaryTable.Table (Elementary.letter m (RingHom.id (Presented eqs)))
      (Elementary.constant (Presented eqs)) :=
    ⟨Units.ext (Elementary.block_one _),fun g u => Units.ext (Elementary.block_mul _ g u),
      fun p => Elementary.constant_tr _ p⟩
  have h := Present.descends (BinaryTable.holds tab) includeTop
  rw [funext (included (m:=m) eqs)] at h
  exact fun w hw => full eqs w (h w hw)

theorem constants {L : System m (Presented eqs) (GroupOf (rows eqs m))} (hl : Named L) :
    Nonempty (Constants L) := by
  let π := PresentedGroup.mk (Prepared.presentation (rows eqs m))
  have h := table eqs m
  refine ⟨⟨fun g => π (BinaryTable.word S g),PresentedGroup.one_of_mem (h (.inl (.inl rfl))),?_,?_⟩⟩
  · intro g u
    have e := h (show BinaryTable.word S (g.trans u) *
        (BinaryTable.word S u * BinaryTable.word S g)⁻¹ ∈ BinaryTable.extra m S from
      .inl (.inr ⟨(g,u),rfl⟩))
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem e).trans (map_mul _ _ _)
  · intro i j ij
    have e := h (show BinaryTable.word S (BinaryTable.transvection (off ij)) *
        (FreeGroup.of (off ij,none))⁻¹ ∈ BinaryTable.extra m S from .inr ⟨off ij,rfl⟩)
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem e).trans (hl (off ij,none))

section Change
variable [Ring R] (φ : Presented eqs →+* R)
def changeRing (m : ℕ) : Elementary.UnitMat (Blocks.Space m) (Presented eqs) →*
    Elementary.UnitMat (Blocks.Space m) R :=
  Units.map (φ.mapMatrix (m:=Blocks.Space m)).toMonoidHom

lemma image (p : Letter m S) : changeRing eqs φ m (standard eqs m p) = ambient φ m p := by
  apply Units.ext
  have ij : Blocks.top p.1.val.1 ≠ Blocks.top p.1.val.2 := fun e => p.1.property (Sum.inl.inj e)
  change φ.mapMatrix (standard eqs m p).val = (ambient φ m p).val
  rw [standard,ambient,ambient,Elementary.val ij,Elementary.val ij,map_add,map_one]
  exact congrArg (1 + ·) (Matrix.map_single _ _ _ φ)

theorem true_in_model (v : Fin l → RowSet eqs m) :
    Present.Holds (ambient φ m) (Prepared.presentation (fun j => rows eqs m (v j))) := by
  have h : Present.Holds (standard eqs m) (Prepared.presentation (fun j => rows eqs m (v j))) := by
    rintro _ ⟨j,rfl⟩
    exact (v j).property
  have p := Present.descends h (changeRing eqs φ m)
  rwa [funext (image (m:=m) eqs φ)] at p
end Change

theorem realize {h : ℕ} {F : Type} [Field F] [Algebra K F] [Finite F] [Fintype S]
    [Fintype (Spelling.H m S F)] [Finite O] (a : Index m) (r : Fin h → Spelling.Script m S F)
    (v : Fin l → RowSet eqs m)
    (hr : ∀ (G : Type) [Group G] (u : Spelling.H m S F → G), Heis.Laws u →
      Present.Holds u (Prepared.presentation r)) :
    Realize eqs (Spelling.layout a r (fun j => rows eqs m (v j))) := by
  classical
  intro w hw
  obtain ⟨B,ringB,finB,binB,algB,φ,hφ⟩ := FiniteImage.extend F hw
  letI : Fintype (Model.GroupOf m B) := Fintype.ofFinite _
  exact ⟨Model.GroupOf m B,inferInstance,inferInstance,inferInstance,Model.trial a φ w F,
    Model.pass a r _ φ w (hr _ _ (Blocks.laws φ)) (true_in_model eqs φ v) hφ⟩

end FiniteModules.TrueRows
