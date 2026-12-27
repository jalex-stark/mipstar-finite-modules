import Support.CanonRound
import Support.VanishEndpoint

/-! The pointwise rule lifts its prescribed quotient value. Neither
the representing sequence nor its polar factors are chosen from a
limit witness or a selected subsequence. -/
noncomputable section
namespace Canon
open Gadget Vanish Filter MIPStar.Connes.AltPort
variable {ι A : Type} (f : Vanish.Gauge ι) (d : ι → ℕ)

def atIndex (i : ι) : controlled f d →+* CMatrix (d i) where
  toFun a := a.val i
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Preservation of vanishing left and right errors under division by two. -/
def half (a : controlled f d) : controlled f d :=
  ⟨(2:ℂ)⁻¹ • a.val,by
    intro y h
    obtain ⟨u,v⟩ := a.property y h
    rw [smul_mul_assoc,mul_smul_comm]
    exact ⟨scale _ u, scale _ v⟩⟩

theorem twice_half (a : controlled f d) : half f d a + half f d a = a := by
  apply Subtype.ext
  change ((2:ℂ)⁻¹ • a.val) + ((2:ℂ)⁻¹ • a.val) = a.val
  rw [← add_smul,show (2:ℂ)⁻¹+(2:ℂ)⁻¹=1 by norm_num,one_smul]

def pin (Z : ∀ i, UnitaryMatrix (d i)) := half f d (1 - lift f d Z)

theorem pin_send (c : Context f d A) (s : A → Bool) :
    send (pin f d (fun i => c.U i s)) = c.proj s := by
  apply Vanish.cancel
  rw [← Context.s_add,pin,twice_half,c.twice]
  rfl

variable (Z : ∀ i, UnitaryMatrix (d i))
    (X : Site → ∀ i, UnitaryMatrix (d i)) (F : ∀ i, UnitaryMatrix (d i))

def representative : controlled f d :=
  raw (pin f d Z) (fun s => lift f d (X s)) (lift f d F)

lemma at_representative (i : ι) :
    (representative f d Z X F).val i = candidate (Z i) (fun j => X j i) (F i) :=
  map_raw (atIndex f d i) (pin f d Z) (fun s => lift f d (X s)) (lift f d F)

theorem representative_send (c : Context f d A) (s : A → Bool) :
    send (representative f d (fun i => c.U i s) X F) =
      raw (c.proj s) (fun j => sign f d (X j)) (sign f d F) := by
  rw [← pin_send]
  exact map_raw (rel f d).mk' _ _ _

theorem transfer (a : controlled f d) (U : ∀ i, UnitaryMatrix (d i))
    (h : IsU (send a))
    (bound : ∀ i, rectHSNorm (d i) ((U i).val - a.val i) ≤
      rectHSNorm (d i) (star (a.val i) * a.val i - 1)) : sign f d U = send a := by
  have e := (Vanish.eq (Vanish.adj f d a * a) 1).mp h.left
  apply (Vanish.eq (lift f d U) a).mpr
  change Vanish.Small f d (star a.val * a.val - 1) at e
  unfold Vanish.Small at e ⊢
  exact Sec7.Smooth.rapid_squeeze (fun i => rectHSNorm_nonneg _ _) bound e

/-- When the candidate has unitary image, the polar estimate identifies
the preselected finite unitaries with this same quotient element. -/
theorem polar_image (h : IsU (send (representative f d Z X F))) :
    sign f d (fun i => round (Z i) (fun j => X j i) (F i)) =
      send (representative f d Z X F) := by
  refine transfer f d (representative f d Z X F)
    (fun i => round (Z i) (fun j => X j i) (F i)) h ?_
  intro i
  rw [at_representative]
  exact round_bound (Z i) (fun j => X j i) (F i)

theorem image (c : Context f d A) (s : A → Bool)
    (h : IsU (raw (c.proj s) (fun j => sign f d (X j)) (sign f d F))) :
    sign f d (fun i => round (c.U i s) (fun j => X j i) (F i)) =
      raw (c.proj s) (fun j => sign f d (X j)) (sign f d F) := by
  rw [← representative_send] at h ⊢
  exact polar_image f d _ X F h

end Canon
