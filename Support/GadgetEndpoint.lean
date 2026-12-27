import Support.GadgetChecks

/-! Simultaneous signed equations over arbitrary shared labels, inverses
and identity. The input is already split into products of two operands.
The complete strategy uses four blocks and a single common qubit. -/
namespace Gadget
variable {L E : Type*} {R : Type*} [Ring R] [StarRing R]
inductive Term (L : Type*) where
  | id
  | label (l : L)
  | inv (l : L)

namespace Term
def eval (p : R) (u : L → R) : Term L → R
  | .id => p
  | .label l => u l
  | .inv l => star (u l)

def edge (X : Site → R) (U : L → Site → Site → R) (i j : Site) : Term L → R
  | .id => X (i+j)
  | .label l => U l i j
  | .inv l => U l j i

theorem decode (f : Frame R) {U : L → Site → Site → R} (h : ∀ l, f.Slots (U l))
    {i j : Site} (ij : i ≠ j) (a : Term L) :
    f.read i j (edge f.X U i j a) = eval (f.p 0) (f.value ∘ U) a := by
  cases a with
  | id => exact f.read_id i j
  | label l => exact f.realizes (h l) ij
  | inv l => exact f.backwards (h l) (Ne.symm ij)

open Model
theorem encoded {u : L → R} (h : ∀ l, IsU (u l)) {i j : Site} (ij : i ≠ j) (a : Term L) :
    (frame R).Matches i j (edge (frame R).X (fun l => slot (u l)) i j a) ∧
    (frame R).read i j (edge (frame R).X (fun l => slot (u l)) i j a) =
      embed (eval 1 u a) ∧ IsU (eval 1 u a) := by
  cases a with
  | id => exact ⟨(frame R).translation _ _,(frame R).read_id _ _,IsU.one⟩
  | label l => exact ⟨slot_match (h l) i j,slot_read (h l) ij,h l⟩
  | inv l =>
    refine ⟨(frame R).rev (slot_match (h l) j i),?_,(h l).adj⟩
    change (frame R).read i j (slot (u l) j i) = embed (star (u l))
    rw [← (frame R).reverse (slot_match (h l) j i),slot_read (h l) (Ne.symm ij)]
    rw [embed,embed,adjoint]
    congr 1; funext t; by_cases ht : t=0 <;> simp [spike,ht]

omit [StarRing R] in
theorem lifted (X : Site → R) (U : L → Site → Site → R) (i j : Site) (a : Term L) :
    edge (fun s => Qubit.lift (X s)) (fun l t r => Qubit.lift (U l t r)) i j a =
      Qubit.lift (edge X U i j a) := by cases a <;> rfl
end Term

structure Equation (L : Type*) where
  neg : Bool
  x : Term L
  y : Term L
  z : Term L

def Solves (q : E → Equation L) (p : R) (u : L → R) : Prop :=
  ∀ e, Term.eval p u (q e).x * Term.eval p u (q e).y = twist (q e).neg (Term.eval p u (q e).z)

structure Checks (q : E → Equation L) (c : Coordinates R) (X : Site → R)
    (U : L → Site → Site → R) : Prop where
  common : c.Common X
  labels : ∀ l, c.Label X (U l)
  tests : ∀ e, c.Triangle (q e).neg 0 east north
    (Term.edge X U 0 east (q e).x) (Term.edge X U east north (q e).y)
    (Term.edge X U 0 north (q e).z)

theorem sound {q : E → Equation L} {c : Coordinates R} {X : Site → R}
    {U : L → Site → Site → R} (torsion : ∀ x : R, x = -x → x = 0)
    (h : Checks q c X U) :
    ∃ u : L → R, (∀ l, c.p 0 * u l = u l ∧ u l * c.p 0 = u l ∧
      u l * star (u l) = c.p 0 ∧ star (u l) * u l = c.p 0) ∧ Solves q (c.p 0) u := by
  let f := c.frame torsion h.common
  have hs (l : L) : f.Slots (U l) := c.slots torsion h.common (h.labels l)
  refine ⟨f.value ∘ U,?_,?_⟩
  · intro l
    have hv := f.support 0 east (U l 0 east)
    exact ⟨hv.1,hv.2,f.value_unitary (hs l)⟩
  intro e
  have ij : (0:Site) ≠ east := by decide
  have jk : east ≠ north := by decide
  have ik : (0:Site) ≠ north := by decide
  have g := f.extract ij jk ik (c.gate torsion h.common (h.tests e))
  change Term.eval (f.p 0) (f.value ∘ U) (q e).x * Term.eval (f.p 0) (f.value ∘ U) (q e).y =
    twist (q e).neg (Term.eval (f.p 0) (f.value ∘ U) (q e).z)
  rw [← Term.decode f hs ij (q e).x,← Term.decode f hs jk (q e).y,
    ← Term.decode f hs ik (q e).z]
  exact g

open Model
theorem complete {q : E → Equation L} {u : L → R} (hu : ∀ l, IsU (u l)) (h : Solves q 1 u) :
    Checks q (Qubit.amplify ((frame R).coordinates total)) (fun s => Qubit.lift (T s))
      (fun l i j => Qubit.lift (slot (u l) i j)) := by
  refine ⟨Qubit.common (frame R) total,fun l => Qubit.label (frame R) total (slots (hu l)),?_⟩
  intro e
  rw [Term.lifted,Term.lifted,Term.lifted]
  have ij : (0:Site) ≠ east := by decide
  have jk : east ≠ north := by decide
  have ik : (0:Site) ≠ north := by decide
  obtain ⟨fx,hx,ux⟩ := Term.encoded hu ij (q e).x
  obtain ⟨fy,hy,uy⟩ := Term.encoded hu jk (q e).y
  obtain ⟨fz,hz,_⟩ := Term.encoded hu ik (q e).z
  exact Qubit.triangle (frame R) total (realize ij jk ik fx fy fz ux uy hx hy hz (h e))

end Gadget
