import FiniteModules.Charts
import FiniteModules.DirectTransfer
import FiniteModules.Axes
import FiniteModules.Game
import FiniteModules.Attainment

/-! The matrix route to the same reduction. The rank, both block
charts, the finite test window, the auxiliary field and the layout all
precede the input. The only analytic theorem still used as a parameter
here is the general matrix internality theorem. -/
noncomputable section
namespace FiniteModules
open Sec7 Sec5.Linearize Parameters MIPStar Filter
open Nat.Partrec (Code)

variable {S O : Type} [Fintype S] [Finite O] (eqs : O → List S × Option (List S))

theorem direct_groups :
    ∃ (m : ℕ) (D : Layout m S (AuxName m S)),
      Printable D ∧ Auxiliary D ∧ Suffix.Adequate D.a eqs D.ambient ∧ Realize eqs D := by
  obtain ⟨m,a,l,v,ok⟩ := TrueRows.finite eqs
  let F := FieldOf (Fintype.card S) m
  let t := fun j => TrueRows.rows eqs m (v j)
  obtain ⟨h,r,hu,models⟩ := Heis.presentation (Axis m S) F
  let D : Layout m S (AuxName m S) := Spelling.layout a r t
  refine ⟨m,D,Spelling.printable a r t,?_,ok,TrueRows.realize eqs a r v models⟩
  letI : Fintype F := Fintype.ofFinite _
  have large : 2*(Fintype.card (Axis m S) : ℝ) < Real.sqrt (Fintype.card F : ℝ) := by
    have card : Fintype.card F = Nat.card F := Nat.card_eq_fintype_card.symm
    rw [lengthH,card]
    exact field_large (Fintype.card S) m
  have hs := Heis.certificate hu Blocks.twice large
  unfold Auxiliary
  rw [← lengthH m S]
  change Identity (Prepared.presentation r) (Decompose.signed (AuxName m S)) _
  convert hs using 1

theorem direct_for_clock (alt : Published.ALT) (w : Code → List S)
    (num : Numbered w) (clock : ∀ c, (c.eval 0).Dom ↔ ModuleDetected eqs (w c)) :
    Attained := by
  obtain ⟨m,D,printable,aux,ok,realize⟩ := direct_groups eqs
  obtain ⟨G,b,reg,hb,fit,yes,extract⟩ := build_game _ _ _ D printable w num
  apply finish_perfect reg hb (fun c h => yes c (realize _ ((clock c).mp h)))
  intro p hp d e A hA
  obtain ⟨n,fn,dn,nn,T,r,hr,rapid,pass⟩ := extract p d e A hA
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have det := transfer_direct alt aux ok U hu ((scale_top b p).mono_left hu)
    hr (fun j => (rapid j).mono_left hu) (w := fun i => w (p i)) (fun i => fit i (p i)) T pass
  obtain ⟨i,hi⟩ := det.exists
  exact hp i ((clock _).mpr hi)

theorem attained_of_alt (alt : Published.ALT) : Attained := by
  obtain ⟨X,Q,E,fx,fq,fe,M,v,num,clock⟩ := clock_reduction
  exact direct_for_clock (Stack.rel M) alt (fun c => Stack.input (v c)) num clock

theorem of_alt (alt : Published.ALT) : HaltingReducesToQValueGap :=
  (attained_of_alt alt).to_gap

end FiniteModules
