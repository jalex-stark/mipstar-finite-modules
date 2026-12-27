import Support.RootTravel
import Support.RootWheels
import Support.RootLetters

/-! One rank supplies both concrete matrix charts. -/
noncomputable section
namespace RootCycle
open RootWindow Improve.Bit.Canonical
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {Y O : Type} [Fintype Y]

theorem charts (eqs : O → List Y × Option (List Y)) :
    ∃ (m : ℕ) (_ : 4 ≤ m) (a : Index m) (B : ℝ),
      Nonempty (WideChart (globalList eqs m) B) ∧
      Nonempty (WideChart (stabilizingList a eqs) B) ∧
      72 * (16777216*(RootSOS.upper B)^4)^2 ≤ RankTail.N m := by
  obtain ⟨m,k,h,rank,pk,ph,mk,mh,sk,sh,sz⟩ := RootScale.obtain_rank (Fintype.card Y)
  obtain ⟨K,fK,iK,cK,aK,bK,qK,_⟩ := RootScale.obtain_field k pk
  obtain ⟨H,fH,iH,cH,aH,bH,qH,_⟩ := RootScale.obtain_field h ph
  let a := index m rank
  refine ⟨m,rank,a,RootScale.bound (Fintype.card Y) m,⟨?_⟩,⟨?_⟩,sz⟩
  · exact (ambient m k pk mk).wide eqs bK (by omega) (by simp)
      (by rw [qK]; exact sk) (global_covers eqs m) (global_supported eqs m) (global_card Y m)
  · exact (parabolic m h ph mh a.base).wide eqs bH (by omega) (by simp)
      (by rw [qH]; exact sh) (stabilizing_covers a eqs) (stabilizing_supported a eqs)
      (stabilizing_card Y a)

end RootCycle
