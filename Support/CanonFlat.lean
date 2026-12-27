import Support.CanonFlatMap
import Support.ChainLoss
import Mathlib.Data.Matrix.Composition

/-! The four-coordinate construction and its common auxiliary qubit
are ordinary complex matrices of dimension 8d. The flattening is
independent of the labels, the equations and the chosen solution. -/
noncomputable section
namespace Canon
open Gadget MIPStar.Connes.AltPort

namespace Flat
abbrev Space (d : ℕ) := (Fin 2 × Site) × Fin d
abbrev Nested (d : ℕ) := Qubit.Amp (Model.Four (CMatrix d))

lemma card (d : ℕ) : Fintype.card (Space d) = 8*d := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    show Fintype.card Site = 4 by decide]

def collapse (d : ℕ) : Nested d →+* Play.Mat (Space d) :=
  ((Matrix.compRingEquiv (Fin 2) Site (CMatrix d)).trans
    (Matrix.compRingEquiv (Fin 2 × Site) (Fin d) ℂ)).toRingHom

theorem adj (d : ℕ) (m : Nested d) : collapse d (star m) = star (collapse d m) := by
  ext i j
  rfl

def coordinates (d : ℕ) : Coordinates (Play.Mat (Space d)) :=
  Map.coordinates (collapse d) (adj d)
    (Qubit.amplify ((Model.frame (CMatrix d)).coordinates Model.total))

def X (d : ℕ) (s : Site) : Play.Mat (Space d) := collapse d (Qubit.lift (Model.T s))

variable {L E : Type} {d : ℕ} (u : L → UnitaryMatrix d)

def U (l : L) (i j : Site) : Play.Mat (Space d) :=
  collapse d (Qubit.lift (Model.slot (u l).val i j))

theorem slot_obs (l : L) (i j : Site) : Obs (U u l i j) :=
  Map.obs (collapse d) (adj d)
    (Qubit.obs (Model.slot_match (Chain.isU_val (u l)) i j).sign)

theorem translation_obs (d : ℕ) (s : Site) : Obs (X d s) :=
  Map.obs (collapse d) (adj d) (Qubit.obs ((Model.frame (CMatrix d)).sign s))

theorem checks {q : E → Equation L} (h : Solves q 1 (fun l => (u l).val)) :
    Checks q (coordinates d) (X d) (U u) :=
  Map.checks (collapse d) (adj d) (Gadget.complete (fun l => Chain.isU_val (u l)) h)

end Flat

theorem flat {L E : Type} (q : E → Equation L) {d : ℕ} [NeZero d]
    (u : L → UnitaryMatrix d) (h : Solves q 1 (fun l => (u l).val)) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n)
      (c : Coordinates (Play.Mat n)) (X : Site → Play.Mat n)
      (U : L → Site → Site → Play.Mat n), Checks q c X U :=
  ⟨Flat.Space d,inferInstance,inferInstance,inferInstance,Flat.coordinates d,
    Flat.X d,Flat.U u,Flat.checks u h⟩

end Canon
