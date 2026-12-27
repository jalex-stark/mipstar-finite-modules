import Support.WireCost
import Support.WirePattern

/-! There are just 54 sign and orientation patterns. For each tolerance
a single positive cost threshold works for every one, in every dimension.
The assignment is computed before the equation is sampled. -/
noncomputable section
namespace Wire
open Filter Gadget Joint MIPStar.Connes.AltPort
open scoped Topology
variable {L : Type} {d : ℕ}
def rounded (p : Port L → Row d) (l : L) : UnitaryMatrix d :=
  Canon.round ((p root).W (Vanish.Context.member Prod.fst 0))
    (X Row.W p) (U Row.W p l 0 east)

abbrev test (s : Shape) := board (template s)

def localLoss (s : Shape) (p : (test s).Loc → Row d) :=
  Chain.loss (template s) (rounded (p ∘ Sum.inl))

theorem rapid_zero {k : ℕ → ℕ} (s : Shape) {D : ℕ → ℕ} (p : ∀ i, (test s).Loc → Row (D i))
    (low : Sec7.Smooth.Rapid atTop k (fun i => (test s).cost (p i))) :
    Sec7.Smooth.Rapid atTop k (fun i => localLoss s (p i)) := by
  let ports := fun j => (test s).ctx p low (.inl j)
  have h := Readout.tests (template s) ports ((test s).pass_limit p low)
  let Xs := fun j i => X Row.W (p i ∘ Sum.inl) j
  let Us := fun l j t i => U Row.W (p i ∘ Sum.inl) l j t
  exact Canon.binary (template s) (f:=(atTop,k)) (d:=D) (ports root) Prod.fst Xs Us h

theorem continuous_zero (s : Shape) {D : ℕ → ℕ} (p : ∀ i, (test s).Loc → Row (D i))
    (low : Tendsto (fun i => (test s).cost (p i)) atTop (𝓝 0)) :
    Tendsto (fun i => localLoss s (p i)) atTop (𝓝 0) := by
  apply Sec7.Smooth.Rapid.limit (k := fun _ => 1)
  apply rapid_zero s p
  intro j
  simpa only [Nat.cast_one,one_pow,one_mul] using low

theorem one_shape (s : Shape) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d : ℕ) (p : (test s).Loc → Row d),
      (test s).cost p ≤ η → localLoss s p ≤ ε := by
  by_contra! no
  let t := fun i : ℕ => 1/((i:ℝ)+1)
  have tp (i) : 0 < t i := by unfold t; positivity
  have tz : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose D p low high using fun i => no (t i) (tp i)
  have h := continuous_zero s (D:=D) p (squeeze_zero (fun i => (test s).nn (p i)) low tz)
  obtain ⟨i,hi⟩ := (h.eventually (gt_mem_nhds he)).exists
  exact (high i).not_ge (le_of_lt hi)

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (s : Shape) (d : ℕ) (p : (test s).Loc → Row d),
      (test s).cost p ≤ η → localLoss s p ≤ ε := by
  choose t pos h using fun s => one_shape s he
  have ne : (Finset.univ : Finset Shape).Nonempty :=
    ⟨(true,.unit,.unit,.unit),Finset.mem_univ _⟩
  obtain ⟨s,_,least⟩ := Finset.exists_min_image Finset.univ t ne
  exact ⟨t s,pos s,fun r d p hr => h r d p (hr.trans (least r (Finset.mem_univ _)))⟩

end Wire
