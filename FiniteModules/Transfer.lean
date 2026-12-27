import FiniteModules.Internal
import FiniteModules.Tests

/-! Specialize finite correction to the fixed names and actual suffix pairs. -/
noncomputable section
namespace FiniteModules
open Filter Topology Sec4.Characters Sec5 Sec5.Tables Sec5.Linearize Sec7
open Geometry TestBridge Improve.Bit Improve.Bit.Canonical Parameters
open BinTransport (letters)

variable {m : ℕ} {S H O : Type} [Fintype S] [Fintype H] [Nonempty H] [Finite O]
    {eqs : O → List S × Option (List S)} {D : Layout m S H}
    {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    {k : ℕ → ℕ} {e : ℕ → ℝ} {w : ℕ → List S}

set_option maxHeartbeats 1800000 in
theorem transfer (alt : Published.ALT) (ready : Ready (Fintype.card S) m)
    (roots : NamedRoots eqs D) (aux : Auxiliary D) (amb : Ambient D) (par : Parabolic D)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hn : Tendsto k (U : Filter ℕ) atTop) (he : ∀ i, 0 ≤ e i)
    (hr : Smooth.Rapid (U : Filter ℕ) k e)
    (fit : ∀ i, D.Fits (w i) (k i)) (A : ∀ i, Trial m S H (n i))
    (pass : ∀ i, (A i).Pass D (w i) (e i)) :
    ∀ᶠ i in (U : Filter ℕ), ModuleDetected eqs (w i) := by
  let a := D.a
  letI : Nonempty (Letter m S) := ⟨(off (a.ne a.base),none)⟩
  letI : Nonempty (Base S a.base) := ⟨⟨(off (a.ne a.base),none),(a.ne a.base).symm⟩⟩
  obtain ⟨L,named,⟨constants⟩⟩ := roots
  obtain ⟨orbit,shape⟩ := named.data (constants.consistent named a)
  obtain ⟨h5,hm,hm',hv,hv',ht₁,ht₂,hsize⟩ := ready
  obtain ⟨_,z,hz⟩ := aux
  obtain ⟨_,y,hy⟩ := amb
  obtain ⟨_,b,hb⟩ := par
  let κ := 1 / (4 * (axes (Fintype.card S) m : ℝ))
  have hax : 1 ≤ (axes (Fintype.card S) m : ℝ) := by
    exact_mod_cast (show 1 ≤ axes (Fintype.card S) m by unfold axes; omega)
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : κ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hax])
  let W := fun i => (A i).W
  have hW : ∀ i g, Un (W i g) := fun i => (pass i).1.1
  have hrel : ∀ i g, g ∈ Prepared.presentation D.aux →
      (matrixTrace (n i)).Q (W i g - 1) ≤ (e i)^2 := by
    rintro i _ ⟨l,rfl⟩
    exact (pass i).2.1 l
  obtain ⟨B,lift,inc⟩ := internal_of_heat alt U hU W hW (Decompose.signed H)
    (Equiv.sumComm H H) Decompose.flip hz hk hk' hn he hr hrel
  have hε : Tendsto e (U : Filter ℕ) (𝓝 0) := by
    simpa only [pow_zero,one_mul] using hr 0
  have fwd (i s) : Normalizes (A i).U ((A i).u s) D.depth (e i) :=
    fun j => ⟨D.conjugate (.inl s) j, D.depth_le _ _, (pass i).2.2.1 (.inl s) j⟩
  have back (i s) : Normalizes (A i).U (star ((A i).u s)) D.depth (e i) :=
    fun j => ⟨D.conjugate (.inr s) j, D.depth_le _ _, (pass i).2.2.1 (.inr s) j⟩
  have hL (l) : Tendsto (fun i => (matrixTrace (n i)).Q
      (word (letters (A i).u) (D.ambient l) - 1)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun i => (matrixTrace (n i)).nn _) (fun i => (pass i).2.2.2.1 l)
  refine Sec5.corrected_from_matrices hn he hr B (Decompose.signed H) W hW
    (Equiv.sumComm H H) Decompose.flip hz hk hk' hrel lift inc (fun i => (A i).u)
    (fun i => (pass i).1.2.1) D.depth hε fwd back D.ambient hy hm hm' hL
    (fun i => table a (w i)) (fun i => D.sign (w i)) 1
    (fun i => by rw [pow_one]; exact (fit i).1)
    (fun i j => by rw [pow_one]; exact (fit i).2.1 j)
    (fun i j => by rw [pow_one]; exact (fit i).2.2 j)
    (test S a) input eqs w (fun i => indexOf (w i))
    (fun _ => rfl) (fun _ _ _ _ => rfl) (fun i => adjacent a (w i))
    orbit hb hv hv' (by omega) ht₁ ht₂ hsize (fun q h => shape.algebra q h)
    (fun i => (A i).J) (fun i => (pass i).1.2.2)
    (fun i => (pass i).2.2.2.2.1) (fun i => (pass i).2.2.2.2.2.1)
    (fun i => (A i).zero D (w i)) ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
    (fun i => (matrixTrace (n i)).nn _) (fun i => (pass i).2.2.2.2.2.2)

end FiniteModules
