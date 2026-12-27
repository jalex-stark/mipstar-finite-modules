import FiniteModules.Checklist

/-! The explicit reserve bounds every position, every instance set, the
expanded words and the volume of the printed comparison game. -/
noncomputable section
namespace FiniteModules.Checks
open Sec7.TestBridge Sec4.Characters
variable {m : ℕ} {S H : Type}

theorem positions (w : List S) : Fintype.card (Pos w) ≤ w.length+1 := by
  classical
  let f : Pos w → ↥w.tails.toFinset :=
    fun p => ⟨p.val,by rw [List.mem_toFinset,List.mem_tails]; exact p.property⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun x : ↥w.tails.toFinset => x.val) e)
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at h
  exact (h.trans (List.toFinset_card_le _)).trans_eq (List.length_tails w)

theorem instances (D : Layout m S H) (w : List S) (j : Kind D.a S) :
    Fintype.card (Tuple.Instances (Pos w) (Occ w) j) ≤ w.length+1 := by
  rcases j with _|_|_|d
  · exact positions w
  · exact positions w
  · exact positions w
  · exact (Fintype.card_le_of_injective (fun x : Occ w d => x.val)
      Subtype.val_injective).trans (positions w)

variable [Fintype S] [Fintype H]
theorem length_bound (D : Layout m S H) (w : List S) (p : Pos w) (i : V m) :
    (D.sign w (p,i)).length ≤ Packet.width (file D w) := by
  obtain ⟨j,hj⟩ := Packet.occurs (file D w) (square_mem D w p i)
  have h := Packet.fits (file D w) j
  rw [hj] at h
  have e : (sign D p.val i).length = (D.sign w (p,i)).length := by
    simp only [sign,Layout.sign]
    split <;> simp
  simp only [square,eqn,List.length_append,List.length_nil,e] at h
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)

theorem fits (D : Layout m S H) (w : List S) {k : ℕ} (hk : reserve D w ≤ k) :
    D.Fits w k := by
  unfold reserve at hk
  refine ⟨?_,?_,fun j => (instances D w j).trans (by omega)⟩
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (positions w)).trans (by omega)
  · rintro ⟨p,i⟩
    have h := length_bound D w p i
    unfold Packet.volume at hk
    exact h.trans (by omega)

theorem volume_le (D : Layout m S H) (w : List S) :
    Packet.volume (file D w) ≤ reserve D w := Nat.le_add_left _ _

end FiniteModules.Checks
