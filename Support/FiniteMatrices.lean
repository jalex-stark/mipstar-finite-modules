import Support.Sec7.Endpoint
import Support.Pieces

/-!
# Conditional recovery from matrix tests

All data used to state the finite estimates and algebraic laws are fixed across
the coordinates. In particular this input has no dependence on the growing
program, the selected suffixes, the matrices, or the tested signs.
-/
noncomputable section
namespace Sec5
open Sec7 Tables
open Finset Filter Topology TestBridge Geometry Prepared
open BinTransport (letters)
open Decompose (expansionRate coeff tailCost)

variable {ι P O : Type} [Finite P] [Finite O] {n : ℕ}
    {Λ H I J N : Type*} {C B D S : Type} {X : ι → Type} {Y : ι → D → Type}
    [Fintype Λ] [Fintype C] [Fintype B] [Fintype D]
    [Fintype S] [Nonempty S] [Fintype I] [Nonempty I] [Fintype J] [Fintype N]
    [∀ i, Fintype (X i)] [∀ i d, Fintype (Y i d)]
    {m : ι → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]
    {ω : Filter ι} {k : ι → ℕ} {e ε : ι → ℝ}
    {R : Set (FreeGroup H)} {κ μ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}
local notation "M" i => Matrix (m i) (m i) ℂ
local notation "T" i => matrixTrace (m i)

set_option maxHeartbeats 1600000 in
theorem finite_from_matrices
    (hn : Tendsto k ω atTop) (he : ∀ i, 0 ≤ e i) (hr : Smooth.Rapid ω k e)
    (A : ∀ i, StarSubalgebra ℂ (M i)) (g : I → FreeGroup H)
    (W : ∀ i, FreeGroup H →* M i) (hW : ∀ i w, Un (W i w))
    (σ : Equiv.Perm I) (hs : ∀ j, g (σ j) = (g j)⁻¹)
    (hz : Certificate.SOS R (Certificate.lazyD g) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hrel : ∀ i w, w ∈ R → (T i).Q (W i w - 1) ≤ (e i)^2)
    (lift : Lifts ω A (fun i j => W i (g j)))
    (inc : CentralInLimit A (fun i j => W i (g j)) ω)
    (u : ∀ i, S → M i) (hu : ∀ i s, Un (u i s))
    (l₀ : ℕ) (hε : Tendsto ε ω (𝓝 0))
    (forward : ∀ i s, Normalizes (fun j => W i (g j)) (u i s) l₀ (ε i))
    (back : ∀ i s, Normalizes (fun j => W i (g j)) (star (u i s)) l₀ (ε i))
    (rel : Λ → List (S ⊕ S))
    {y : N → MonoidAlgebra ℝ (PresentedGroup (presentation rel))}
    (hy : Certificate.SOS (presentation rel) (Certificate.lazyD (Decompose.signed S)) μ y)
    (hm : 0 < μ) (hm' : μ ≤ 1)
    (hL : ∀ l, Tendsto (fun i => (T i).Q (word (letters (u i)) (rel l) - 1)) ω (𝓝 0))
    (F : ∀ i, Tuple.Data (Vec n) C B D (X i) (S ⊕ S) (Y i))
    (w : ∀ i, X i × (Vec n) → List I) (p : ℕ)
    (hp : ∀ i, Fintype.card (X i × (Vec n)) ≤ k i ^ p)
    (hl : ∀ i j, (w i j).length ≤ k i ^ p)
    (hcount : ∀ i j, Fintype.card (Tuple.Instances (X i) (Y i)
      (j : Tuple.Index (Vec n) C B D)) ≤ k i ^ p)
    (R₀ : Rules (Vec n) C B D (S ⊕ S)) (d₀ : P → Fin n → D)
    (equations : O → List P × Option (List P)) (program : ι → List P)
    (idx : ∀ i, List P → X i)
    (hrules : ∀ i, rules (F i) = R₀)
    (hbasis : ∀ i s j l, (F i).row (d₀ s j) l = if j = l then 1 else 0)
    (hpair : ∀ i s v, s :: v <:+ program i →
      ∀ j, Counting.usesPair (F i) (idx i v) (idx i (s :: v)) (d₀ s j))
    (hmodel : Selected.FiniteInput ω R₀ d₀ rel equations (expansionRate S μ))
    (flip : ∀ i, M i) (hflip : ∀ i, Un (flip i)) :
    let U := fun i j => W i (g j)
    let Z := fun i j => word (U i) (w i j)
    (∀ i j, cost (T i) (U i) (Z i j) ≤ e i ∧ (T i).Q (Z i j * Z i j - 1) ≤ e i) →
    (∀ i j x, (T i).Q
      (matrix (Z i) (letters (u i)) (Tuple.lhs (F i) j) x -
       matrix (Z i) (letters (u i)) (Tuple.rhs (F i) j) x) ≤ e i) →
    (∀ i x, Z i (x,0) = 1) →
    Tendsto (fun i => let a := Z i (idx i (program i), (F i).first)
      (T i).Q (flip i * a * star (flip i) + a)) ω (𝓝 0) →
    ∀ᶠ i in ω, Linearize.ModuleDetected equations (program i) := by
  intro U Z tests tuple zero anti
  obtain ⟨_,ξ,η,δ,hξ,hη,hδ,hpiece⟩ := Sec7.Outcome.transfer_to_piece hn he hr A g W hW σ
    hs hz hk hk' hrel lift inc u hu l₀ hε forward back rel hy hm hm' hL F w p hp hl hcount
    (fun i => idx i (program i)) flip hflip tests tuple zero anti
  exact Selected.finite_from_piece ω R₀ d₀ rel equations hmodel F program idx hrules
    hbasis hpair hξ hη hδ hpiece

end Sec5
