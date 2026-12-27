import Support.RootConcrete
import Support.RootLayout
import Support.RootScale

/-! The signed lists in the two matrix problems consist precisely of
the permitted transvections. Both signs give the same matrix over the
binary algebra. -/
noncomputable section
namespace RootCycle
open RootSOS RootWindow Improve.Bit.Canonical Axial YesRead
variable {m : ℕ} {Y O : Type} (a : Index m) (eqs : O → List Y × Option (List Y))

private lemma negative (g : Letter m Y) :
    FreeGroup.lift (standard eqs) (FreeGroup.of g)⁻¹ = standard eqs g := by
  rw [map_inv,FreeGroup.lift_apply_of]
  have hv : coeff eqs g.2 + coeff eqs g.2 = 0 := by
    simpa only [add_smul,one_smul,zero_smul] using
      congrArg (fun c : ZMod 2 => c • coeff eqs g.2) (show (1:ZMod 2)+1=0 by decide)
  apply inv_eq_of_mul_eq_one_right
  rw [standard,← root_linear,hv]
  exact Units.ext (U_zero _ _)

theorem global_covers (m : ℕ) :
    Covers eqs (fun _ => True) (globalList eqs m) 1 := by
  intro i j h _ s
  have e : globalList eqs m (.inl (off h,s)) = tr h (coeff eqs s) :=
    FreeGroup.lift_apply_of
  rw [← e]
  exact Reaches.self _ _

theorem global_supported (m : ℕ) :
    Supported eqs (fun _ => True) (globalList eqs m) := by
  rintro (g|g)
  · exact ⟨_,_,g.1.property,g.2,trivial,FreeGroup.lift_apply_of⟩
  · exact ⟨_,_,g.1.property,g.2,trivial,negative eqs g⟩

theorem stabilizing_covers :
    Covers eqs (fun j => j ≠ a.base) (stabilizingList a eqs) 1 := by
  intro i j h hj s
  have e : stabilizingList a eqs (.inl ⟨(off h,s),hj⟩) = tr h (coeff eqs s) :=
    FreeGroup.lift_apply_of
  rw [← e]
  exact Reaches.self _ _

theorem stabilizing_supported :
    Supported eqs (fun j => j ≠ a.base) (stabilizingList a eqs) := by
  rintro (g|g)
  · exact ⟨_,_,g.val.1.property,g.val.2,g.property,FreeGroup.lift_apply_of⟩
  · exact ⟨_,_,g.val.1.property,g.val.2,g.property,negative eqs g.val⟩

theorem global_card (Y : Type) [Fintype Y] (m : ℕ) :
    (Fintype.card (Letter m Y ⊕ Letter m Y) : ℝ) ≤ RootScale.bound (Fintype.card Y) m := by
  have hp : Fintype.card (Pair m) ≤ m*m := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective (fun p : Pair m => p.val) Subtype.val_injective
  unfold RootScale.bound
  apply Nat.cast_le.mpr
  change Fintype.card ((Pair m × Option Y) ⊕ (Pair m × Option Y)) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_option]
  calc
    _ ≤ m*m*(Fintype.card Y+1) + m*m*(Fintype.card Y+1) := by gcongr
    _ = 2*(Fintype.card Y+1)*m^2 := by ring
    _ ≤ _ := by gcongr <;> omega

theorem stabilizing_card (Y : Type) [Fintype Y] (a : Index m) :
    (Fintype.card (Base Y a.base ⊕ Base Y a.base) : ℝ) ≤ RootScale.bound (Fintype.card Y) m := by
  refine le_trans ?_ (global_card Y m)
  apply Nat.cast_le.mpr
  rw [Fintype.card_sum,Fintype.card_sum]
  have h := Fintype.card_le_of_injective (fun g : Base Y a.base => g.val) Subtype.val_injective
  exact Nat.add_le_add h h

end RootCycle
