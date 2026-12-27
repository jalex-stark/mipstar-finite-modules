import Support.CanonRound
import Support.GadgetSpread

/-! The exact checks force the explicit polynomial in the slot and
translation operators to solve all equations on the ambient space. -/
namespace Canon
open Gadget Finset
variable {R L E : Type*} [Ring R] [StarRing R]

lemma term_spread (g : Frame R) (mass : ∑ i, g.p i = 1) (u : L → R) (a : Term L) :
    a.eval 1 (g.spread ∘ u) = g.spread (a.eval (g.p 0) u) := by
  cases a with
  | id => exact (g.spread_one mass).symm
  | label _ => rfl
  | inv l => exact g.spread_star (u l)

theorem spread_solutions (g : Frame R) (mass : ∑ i, g.p i = 1)
    {q : E → Equation L} {u : L → R}
    (hu : Word.InCorner (g.p 0) u) (he : Solves q (g.p 0) u) :
    (∀ l, IsU (g.spread (u l))) ∧ Solves q 1 (g.spread ∘ u) := by
  refine ⟨fun l => g.spread_unitary mass (hu.values l), ?_⟩
  intro e
  rw [term_spread g mass,term_spread g mass,term_spread g mass,
    g.spread_mul (hu.atom _) (hu.atom _),he e,g.spread_twist]

theorem read_slots {q : E → Equation L} {c : Coordinates R} {X : Site → R}
    {U : L → Site → Site → R} (torsion : ∀ x : R, x = -x → x = 0)
    (h : Checks q c X U) :
    let g := c.frame torsion h.common
    Word.InCorner (g.p 0) (g.value ∘ U) ∧ Solves q (g.p 0) (g.value ∘ U) := by
  let g := c.frame torsion h.common
  have hs (l : L) : g.Slots (U l) := c.slots torsion h.common (h.labels l)
  refine ⟨⟨g.idemp _,g.sa _,?_⟩,?_⟩
  · intro l
    have hv := g.support 0 east (U l 0 east)
    have ht := g.value_unitary (hs l)
    exact ⟨hv.1,hv.2,ht.1,ht.2⟩
  intro e
  have ij : (0:Site) ≠ east := by decide
  have jk : east ≠ north := by decide
  have ik : (0:Site) ≠ north := by decide
  change (q e).x.eval (g.p 0) (g.value ∘ U) * (q e).y.eval (g.p 0) (g.value ∘ U) =
    twist (q e).neg ((q e).z.eval (g.p 0) (g.value ∘ U))
  rw [← Term.decode g hs ij (q e).x, ← Term.decode g hs jk (q e).y,
    ← Term.decode g hs ik (q e).z]
  exact g.extract ij jk ik (c.gate torsion h.common (h.tests e))

/-- The same formula works for each ambient algebra and each family
of simultaneous equations. It contains no choices from the proof. -/
theorem raw_solves {q : E → Equation L} {c : Coordinates R} {X : Site → R}
    {U : L → Site → Site → R} (torsion : ∀ x : R, x = -x → x = 0)
    (h : Checks q c X U) :
    (∀ l, IsU (raw (c.p 0) X (U l 0 east))) ∧ Solves q 1 (fun l => raw (c.p 0) X (U l 0 east)) := by
  obtain ⟨hc,he⟩ := read_slots torsion h
  exact spread_solutions (c.frame torsion h.common) c.total hc he

end Canon
