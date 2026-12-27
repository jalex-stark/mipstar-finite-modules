import Support.ClockNegativeMove

/-! Nonhalting implies absence of finite detecting modules for the
concrete suffix presentation. No determinism assumption is required. -/
namespace Stack
open Sec5.Linearize
variable {X Q E : Type} (M : Machine X Q E)

theorem infinite_path (u : Core X Q) (h : ¬ Halt M u) :
    ∃ v : ℕ → Core X Q, v 0 = u ∧ ∀ i, step M (v i) (v (i+1)) := by
  let Live := {x // ¬ Halt M x}
  have next (x : Live) : ∃ y : Live, step M x.val y.val := by
    obtain ⟨y,xy⟩ : ∃ y, step M x.val y := by
      by_contra! no
      exact x.property ⟨x.val,.refl,no⟩
    have hy : ¬ Halt M y := by
      rintro ⟨stop,path,done⟩
      exact x.property ⟨stop,path.head xy,done⟩
    exact ⟨⟨y,hy⟩,xy⟩
  choose f hf using next
  let v : ℕ → Live := Nat.rec (motive := fun _ => Live) ⟨u,h⟩ (fun _ x => f x)
  exact ⟨fun i => (v i).val,rfl,fun i => hf (v i)⟩

theorem no_detection (u : Core X Q) (h : ¬ Halt M u) :
    ¬ ModuleDetected (rel M) (input u) := by
  obtain ⟨v,rfl,hv⟩ := infinite_path M u h
  exact ClockRun.no_detection (Negative.run M v hv)

end Stack
