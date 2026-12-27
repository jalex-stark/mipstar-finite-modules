import FiniteModules.TrueRows
import FiniteModules.Window
import Support.RootHalting
import Support.RootInfiniteModel

/-! Apply the two cycle certificates and the limiting action to the same
signed alphabet. Only the finite part is used in expansion and projection.
The published group theorems are unnecessary for these certificates. -/
noncomputable section
namespace FiniteModules.TrueRows
open Sec7 Filter Improve.Bit.Canonical
variable {S O : Type} (eqs : O → List S × Option (List S)) {m : ℕ}

lemma chart_letters : (Axial.standard eqs : Letter m S → _) = standard eqs m := by
  funext p
  apply Units.ext
  symm
  have ij : Blocks.top p.1.val.1 ≠ Blocks.top p.1.val.2 :=
    fun e => p.1.property (Sum.inl.inj e)
  exact Elementary.val ij _

variable [Fintype S] [Finite O]

set_option maxHeartbeats 2400000 in
theorem from_charts (a : Index m) (rank : 4 ≤ m) {B : ℝ}
    (u : RootWindow.WideChart (RootWindow.globalList eqs m) B)
    (v : RootWindow.WideChart (RootWindow.stabilizingList a eqs) B)
    (size : 72 * (16777216*(RootSOS.upper B)^4)^2 ≤ RankTail.N m) :
    ∃ (l : ℕ) (f : Fin l → RowSet eqs m), Suffix.Adequate a eqs (fun i => rows eqs m (f i)) := by
  letI : Nonempty (Letter m S) := ⟨(off (a.ne a.base),none)⟩
  letI : Nonempty (Base S a.base) := ⟨⟨(off (a.ne a.base),none),(a.ne a.base).symm⟩⟩
  have all : RootWindow.Full (FreeGroup.lift (Axial.standard eqs)) (rows eqs m) := by
    rw [chart_letters]
    exact full eqs
  obtain ⟨L,named⟩ := named eqs rank
  obtain ⟨c⟩ := constants eqs named
  obtain ⟨o,shape⟩ := named.data (c.consistent named a)
  have hw := RootWindow.wide_chart (u := Decompose.signed (Letter m S)) all u
  have hx := RootWindow.wide_chart (u := Stabilizer.subgen (test S a)) all v
  obtain ⟨s,⟨orb⟩,⟨w,ws⟩,x,xs⟩ := ((RootWindow.orbit o).and (hw.and hx)).exists
  obtain ⟨μ,ν,t,J,Z,fj,fz,z,y,st,am,pm,lm,pn,ln,tm,tn,sz⟩ :=
    RootSOS.wide_both a _ w x ws xs size
  apply Suffix.enlarge a eqs (rows eqs m) s am pm lm
  exact Suffix.sample_model a eqs _ s orb st pm lm pn ln (by omega) tm tn sz
    (fun q h => shape.infinite_algebra q h)

theorem finite :
    ∃ (m : ℕ) (a : Index m) (l : ℕ) (v : Fin l → RowSet eqs m),
      Suffix.Adequate a eqs (fun i => rows eqs m (v i)) := by
  obtain ⟨m,rank,a,B,⟨u⟩,⟨v⟩,size⟩ := RootCycle.charts eqs
  exact ⟨m,a,from_charts eqs a rank u v size⟩

end FiniteModules.TrueRows
