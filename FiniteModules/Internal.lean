import FiniteModules.Published
import Support.Sec7.FromCertificate

/-! Apply internality *after* the approximate heat orbit has produced the
limiting gap. No gap of an individual coordinate is required. -/
noncomputable section
namespace FiniteModules
open Filter Topology Sec7 Sec7.Geometry Sec7.MatrixHeat Sec7.Certificate
open Published (Mat)

variable {I H J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    {R : Set (FreeGroup H)} {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}
    {k : ℕ → ℕ} {e : ℕ → ℝ}

theorem internal_of_heat (alt : Published.ALT)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (W : ∀ i, FreeGroup H →* Mat (n i)) (hW : ∀ i w, Un (W i w))
    (u : I → FreeGroup H) (σ : Equiv.Perm I) (hs : ∀ j, u (σ j) = (u j)⁻¹)
    (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hn : Tendsto k (U : Filter ℕ) atTop) (he : ∀ i, 0 ≤ e i)
    (hr : Smooth.Rapid (U : Filter ℕ) k e)
    (hrel : ∀ i w, w ∈ R → (matrixTrace (n i)).Q (W i w - 1) ≤ (e i)^2) :
    ∃ A : ∀ i, StarSubalgebra ℂ (Mat (n i)),
      Lifts (U : Filter ℕ) A (fun i j => W i (u j)) ∧
      CentralInLimit A (fun i j => W i (u j)) (U : Filter ℕ) := by
  let f := (U : Filter ℕ)
  let g := fun i j => W i (u j)
  let ψ := fun i => operator (W i) u (k i)
  let A := Certificate.cost R (residual R (lazyD u) κ z)
  let δ := fun i => A * (2 * e i)
  let η := fun i => heatFloor κ (δ i) (k i)
  let ρ := fun i => heatCost I κ (δ i) (k i)
  have hd : Smooth.Rapid f k δ := by
    intro j
    have hh := (hr j).const_mul (A * 2)
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun i => by unfold δ; ring)
  have hb (i) : HeatBounds (g i) (ψ i) (heatConstant κ) (η i) (ρ i) :=
    bounds (W i) u (hW i) (he i) (hrel i) σ hs hz hk hk' (k i)
  obtain ⟨hη,hρ⟩ := heat_rates (S := I) hk hk' hn hd
  have hzero : Tendsto ρ f (𝓝 0) := by simpa only [pow_zero, one_mul] using hρ 0
  have hgap := gap_from_heat g ψ hb hη hzero
  have hg (i j) : g i j ∈ Matrix.unitaryGroup (n i) ℂ :=
    ⟨(hW i (u j)).left,(hW i (u j)).right⟩
  obtain ⟨B,hB⟩ := alt U hU n I g hg
    ⟨heatConstant κ, by unfold heatConstant; positivity, hgap⟩
  refine ⟨B, ?_, ?_⟩
  · intro x hx hc
    obtain ⟨w,hw,_,ht⟩ := (hB x hx).mp hc
    exact ⟨w,hw,ht⟩
  · intro v hv
    have hc (i) : Published.contractive (v i) :=
      fun y => ((matrixTrace (n i)).un_left (hv i).2 y).le
    apply (hB v hc).mpr
    refine ⟨v,fun i => (hv i).1,⟨1,zero_le_one,fun i y => ?_⟩,?_⟩
    · rw [one_mul]
      exact hc i y
    · simp only [sub_self, Published.sq, star_zero, zero_mul, Matrix.trace_zero,
        Complex.zero_re, zero_div]
      exact tendsto_const_nhds

end FiniteModules
