import Support.WireSampler
import Support.HonestBoard
import Support.CanonFlat

/-! Global honest measurements. Only the signed product clause depends on
the sampled equation. All public questions have a fixed measurement. -/
noncomputable section
namespace Wire
open Gadget Joint MIPStar.Connes.AltPort
variable {L : Type} {d : ℕ}
abbrev space := Canon.Flat.Space
abbrev M (d : ℕ) := Play.PVM A (space d)
def pad (u : L → UnitaryMatrix d) : Option L → UnitaryMatrix d
  | none => 1
  | some l => u l

theorem shared (u : L → UnitaryMatrix d) :
    ∃ p : Port (Option L) → M d,
      ∀ q : Equation L, Chain.loss q u = 0 → 0 < d →
      (test (shape q)).Pass Play.PVM.obs (p ∘ route q) := by
  let c := Canon.Flat.coordinates d
  obtain ⟨z,ha,hb,hm⟩ := Joint.coordinates c
  choose t ht using fun i => Joint.single (Canon.Flat.translation_obs d i)
  choose v hv using fun l i j => Joint.single (Canon.Flat.slot_obs (pad u) l i j)
  let p : Port (Option L) → M d := Sum.elim (fun _ => z)
    (Sum.elim t fun e => v e.1 e.2.1 e.2.2)
  refine ⟨p,fun q h hd => ?_⟩
  let m := pad u ∘ plug q
  have zero : Chain.loss (template (shape q)) m = 0 := (loss_plug q (pad u)).trans h
  unfold Chain.loss at zero
  rw [← Slice.normalized] at zero
  have sol : Solves (fun _ : Unit => template (shape q)) 1 (fun l => (m l).val) :=
    fun _ => sub_eq_zero.mp ((rectHSNorm_eq_zero_iff hd _).mp (eq_zero_of_pow_eq_zero zero))
  exact Honest.board _ (Canon.Flat.checks m sol) (p ∘ route q) ha hb hm
    (funext ht) (fun l i j _ => hv (plug q l) i j)

end Wire
