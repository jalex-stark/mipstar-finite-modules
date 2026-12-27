import FiniteModules.PrintTests
import FiniteModules.CheckMatrix
import FiniteModules.Room

/-! The only scale used here is j+2 plus a computable reserve. It covers
the packet, its padded game, the expanded signs and the instance sets.
The common envelope uses the fixed number of signed auxiliary letters. -/
noncomputable section
namespace FiniteModules
open Checks Sec7.Smooth Filter
open Nat.Partrec (Code)

variable {m : ℕ} {S H : Type} [Fintype S] [Fintype H] (D : Layout m S H)

theorem extract_game (w : Code → List S) :
    Extract D w (fun c => Packet.verify (file D (w c))) (fun c => reserve D (w c)) := by
  intro p d e A k low
  have top : Tendsto k atTop atTop := scale_top _ _
  have vol (i) : Packet.volume (file D (w (p i))) ≤ k i :=
    (volume_le D _).trans (Nat.le_add_left _ _)
  obtain ⟨n,u,δ,hn,hd,hδ,h⟩ :=
    Packet.extract top (fun i => file D (w (p i))) vol A low
  let T := fun i => trial (u i) (h i).1
  have he : Rapid atTop k (fun i => envelope H (δ i)) :=
    (hδ.sqrt.add hδ).add (hδ.const_mul (Fintype.card (H ⊕ H)))
  refine ⟨fun i => Fin (n i),fun _ => inferInstance,fun _ => inferInstance,
    fun i => ⟨⟨0,hn i⟩⟩,T,fun i => envelope H (δ i),?_,he,fun i => ?_⟩
  · intro i
    unfold envelope
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (hd i))
      (mul_nonneg (Nat.cast_nonneg _) (hd i))
  · apply Checks.sound (T i) D _ (unitary (u i) (h i).1) (hd i)
    unfold T
    rw [recovers]
    exact h i

theorem exact_game (w : List S) (h : Solved D w) :
    Perfect (Packet.verify (file D w)) := by
  obtain ⟨N,fN,dN,nN,T,ht⟩ := h
  exact Packet.complete _ (assignment T) (solution T D w ht)

theorem build_game : BuildGame := by
  intro m S H fs fh _ D printable w num
  letI : Primcodable S := finiteCoding _
  letI : Primcodable H := finiteCoding _
  have hw := Printing.numbered num
  refine ⟨fun c => Packet.verify (file D (w c)),fun c => reserve D (w c),
    ⟨?_,fun c => ⟨rfl,rfl,(Grid.pos _).ne'⟩⟩,?_,fun j c => ?_,
    fun c => exact_game D (w c),extract_game D w⟩
  · exact Packet.verifyPR.to_comp.comp ((fileC D printable).comp hw)
  · exact (reserveC D printable).comp hw
  · exact Checks.fits D (w c) (Nat.le_add_left _ _)

end FiniteModules
