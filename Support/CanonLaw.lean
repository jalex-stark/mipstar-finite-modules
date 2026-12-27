import Support.VanishEndpoint
import Support.ChainLoss

/-! Descend a single quotient equation to the finite squared loss,
using the specific representatives chosen in advance. -/
noncomputable section
namespace Canon
open Gadget Vanish Filter MIPStar.Connes.AltPort
open scoped Topology
variable {ι L : Type} (f : Vanish.Gauge ι) (d : ι → ℕ) (U : L → ∀ i, UnitaryMatrix (d i))

theorem term_image (t : Term L) :
    send (Words.term f d U t) = t.eval 1 (fun l => sign f d (U l)) := by
  cases t <;> rfl

theorem term_at (t : Term L) (i : ι) :
    (Words.term f d U t).val i = t.eval 1 (fun l => (U l i).val) := by
  cases t <;> rfl

theorem law (q : Equation L)
    (he : q.x.eval 1 (fun l => sign f d (U l)) * q.y.eval 1 (fun l => sign f d (U l)) =
      twist q.neg (q.z.eval 1 (fun l => sign f d (U l)))) :
    Vanish.Decays (fun i => Chain.loss q (fun l => U l i)) f := by
  let x := Words.term f d U q.x * Words.term f d U q.y
  let y := twist q.neg (Words.term f d U q.z)
  have ht (n : Bool) (r : controlled f d) : send (twist n r) = twist n (send r) := by
    cases n <;> rfl
  have e : send x = send y := by
    unfold x y
    rw [Context.s_mul,ht,term_image,term_image,term_image,he]
  have h := (Vanish.eq x y).mp e
  unfold Vanish.Small at h
  refine h.square.congr (fun i => ?_)
  change rectHSNorm (d i) (x.val i - y.val i)^2 = _
  rw [Slice.normalized]
  have h₁ : x.val i = q.x.eval 1 (fun l => (U l i).val) * q.y.eval 1 (fun l => (U l i).val) := by
    rw [← term_at f d U q.x i,← term_at f d U q.y i]
    rfl
  have h₂ : y.val i = twist q.neg (q.z.eval 1 (fun l => (U l i).val)) := by
    rw [← term_at f d U q.z i]
    unfold y
    cases q.neg <;> rfl
  rw [h₁,h₂]
  rfl

end Canon
