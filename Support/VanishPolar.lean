import Support.VanishWords
import Support.SlicePolar
import Support.GadgetSpread

/-! Every quotient unitary lifts on the same sequence of dimensions.
One representative per label works simultaneously for all fixed words. -/
noncomputable section
namespace Vanish
open Filter Gadget MIPStar.Connes.AltPort Matrix
variable {ι L E : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}

theorem polar (x : Limit f d) (h : IsU x) :
    ∃ U : ∀ i, UnitaryMatrix (d i), sign f d U = x := by
  obtain ⟨a,rfl⟩ := onto x
  have e := (eq (adj f d a * a) 1).mp h.left
  choose U hu using fun i => Slice.polar (d i) (a.val i)
  refine ⟨U,(eq (lift f d U) a).mpr ?_⟩
  change Small f d (star a.val * a.val - 1) at e
  unfold Small at e ⊢
  exact Sec7.Smooth.rapid_squeeze (fun i => rectHSNorm_nonneg _ _) hu e

theorem recover (q : E → Word.Equality L)
    {c : Coordinates (Limit f d)} {X : Site → Limit f d}
    {U : Word.Label (Word.Equality.toWord q) → Site → Site → Limit f d}
    (h : Checks (Word.split (Word.Equality.toWord q)) c X U) :
    ∃ V : L → ∀ i, UnitaryMatrix (d i), ∀ e, Small f d (Words.error d V q e) := by
  obtain ⟨u,hu,he⟩ := Word.Equality.spread q torsion h
  choose V hv using fun l => polar (u l) (hu l)
  have hid : (fun l => sign f d (V l)) = u := funext hv
  exact ⟨V,Words.law f d V q (by rw [hid]; exact he)⟩

end Vanish
