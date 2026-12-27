import FiniteModules.Ambient
import FiniteModules.Axes
import FiniteModules.Realization
import FiniteModules.Printing

/-! The groups, presentations, spelling program, certificates and model
are all chosen before the word. Main.lean supplies the game compiler. -/
noncomputable section
namespace FiniteModules
open Parameters Sec7 Sec5.Linearize

private lemma aux_table {I F : Type} [Fintype I] [Field F] [Fintype F] [Algebra K F]
    [ff : Fintype (I × F)] {l : ℕ} {r : Fin l → Spelling.Text (I × F)}
    (hu : Heis.Laws (PresentedGroup.of (rels := Prepared.presentation r)))
    (large : 2*(Fintype.card I : ℝ) < Real.sqrt (Nat.card F : ℝ)) :
    Identity (Prepared.presentation r) (Decompose.signed (I × F))
      (1/(4 * (Fintype.card I : ℝ))) := by
  rw [Nat.card_eq_fintype_card] at large
  have h := Heis.certificate hu Blocks.twice large
  convert h using 1

theorem build_groups : BuildGroups := by
  intro ej fp oz S O fs fo eqs hl m ready
  have hm : 4 ≤ m := le_trans (by decide) ready.1
  let a := Roots.index hm
  let F := FieldOf (Fintype.card S) m
  obtain ⟨l,t,⟨L,names,constants⟩,models⟩ := BinaryTable.presentation fp hl hm
  obtain ⟨h,r,axes,modelsH⟩ := Heis.presentation (Axis m S) F
  obtain ⟨amb,par⟩ := AmbientProof.certificates ej oz hl ready.1 a names models
  let D : Layout m S (AuxName m S) := Spelling.layout a r t
  refine ⟨D,Spelling.printable a r t,⟨L,names,constants⟩,?_,amb,par,?_⟩
  · letI : Fintype F := Fintype.ofFinite _
    have large : 2 * (Fintype.card (Axis m S) : ℝ) < Real.sqrt (Nat.card F : ℝ) := by
      rw [lengthH]
      exact field_large (Fintype.card S) m
    unfold Auxiliary
    rw [← lengthH m S]
    exact aux_table (ff := auxFinite m S) axes large
  · exact Model.realize a r t hm modelsH models

theorem of_game (game : BuildGame) : StageA :=
  assemble build_groups game

end FiniteModules
