import Support.CanonExact
import Support.CanonLift
import Support.CanonLaw

/-! The canonical assignment is fixed before any equation selection.
It uses only the coordinate projection, the shared translations and
one globally specified oriented slot per label. -/
noncomputable section
namespace Canon
open Filter Gadget Vanish MIPStar.Connes.AltPort
open scoped Topology

section Family
variable {ι A E L : Type} {f : Vanish.Gauge ι} {d : ι → ℕ}
    (c : Context f d A) (v : A → Site)
    (X : Site → ∀ i, UnitaryMatrix (d i))
    (U : L → Site → Site → ∀ i, UnitaryMatrix (d i))

def assignment (l : L) (i : ι) :=
  round (c.U i (Context.member v 0)) (fun j => X j i) (U l 0 east i)

theorem solves (q : E → Equation L)
    (h : Probe.Tests q c v (fun j => sign f d (X j)) (fun l a b => sign f d (U l a b))) :
    Solves q 1 (fun l => sign f d (assignment c v X U l)) := by
  obtain ⟨hu,he⟩ := raw_solves Vanish.torsion h.read
  have e : (fun l => sign f d (assignment c v X U l)) =
      (fun l => raw ((c.coordinates v).p 0) (fun j => sign f d (X j))
        (sign f d (U l 0 east))) :=
    funext fun l => image f d X (U l 0 east) c (Context.member v 0) (hu l)
  rw [e]
  exact he

theorem simultaneous (q : E → Equation L)
    (h : Probe.Tests q c v (fun j => sign f d (X j)) (fun l a b => sign f d (U l a b))) (e : E) :
    Vanish.Decays (fun i => Chain.loss (q e) (fun l => assignment c v X U l i)) f :=
  law f d (assignment c v X U) (q e) (solves c v X U q h e)

end Family

/-- Any retained binary pattern with vanishing probe errors gives
vanishing squared error on the original dimension. There is no
dependence of the finite rule on the pattern or on the filter. -/
theorem binary {ι A L : Type} (q : Equation L) {f : Vanish.Gauge ι} {d : ι → ℕ}
    (c : Context f d A) (v : A → Site) (X : Site → ∀ i, UnitaryMatrix (d i))
    (U : L → Site → Site → ∀ i, UnitaryMatrix (d i))
    (h : Probe.Tests (fun _ : Unit => q) c v (fun j => sign f d (X j))
      (fun l a b => sign f d (U l a b))) :
    Vanish.Decays (fun i => Chain.loss q (fun l =>
      round (c.U i (Context.member v 0)) (fun j => X j i) (U l 0 east i))) f :=
  simultaneous c v X U (fun _ : Unit => q) h ()

end Canon
