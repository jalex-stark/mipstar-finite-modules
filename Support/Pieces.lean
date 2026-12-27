import Support.Direct
import Support.ShortSelected

/-! Conditional finite route from the actual selected-piece conclusion of Sec7.
The hypotheses on the fixed algebra and the correction estimates are independent
of the length and identity of the word, and of its suffix tables. -/
noncomputable section
namespace Sec5.Selected
open Filter Topology Finset Sec7 Sec7.Counting Sec7.TestBridge Sec7.BinTransport Tables
open FiniteClusters

variable {ι S G C B D O : Type} {Λ : Type*}
    [Fintype G] [Fintype C] [Fintype B] {m : ℕ} {X : ι → Type} {Y : ι → D → Type}

structure FiniteData (f : Filter ι) (R : Rules (Vec m) C B D (G ⊕ G)) (d : S → Fin m → D)
    (rrel : O → List S × Option (List S)) (q : ι → Sample G) where
  Z : ι → Type
  [pm : ∀ i, PseudoMetricSpace (Z i)]
  [fin : ∀ i, Finite (Z i)]
  E : ∀ i, Z i → ℝ
  J : ∀ i, Family m (q i) → Z i
  U : ∀ i, Z i → Family m (q i)
  base : ∀ i, Z i
  δ : ℝ
  r : ℝ
  K : ℝ
  η : ι → ℝ
  small : ∀ i, E i (base i) ≤ δ
  cutoff : 0 < δ
  slack : 12*δ < r
  mult : 0 < K
  vanishes : Tendsto η f (𝓝 0)
  nn : ∀ i, 0 ≤ η i
  estimates : ∀ᶠ i in f, Bounds (cost R (q i)) (E i) (J i) (U i) δ r K (η i)
  stable : ∀ s x, Good f (fun i => cost R (q i)) x →
    Good f (fun i => cost R (q i)) (fun i => op R d (q i) s (x i))
  laws : ∀ l x, Good f (fun i => cost R (q i)) x →
    Near f (fun i => eval (op R d (q i)) (rrel l).1 (x i))
      (fun i => Sec5.rhs (op R d (q i)) 0 (rrel l).2 (x i))

def FiniteInput (f : Filter ι) (R : Rules (Vec m) C B D (G ⊕ G)) (d : S → Fin m → D)
    (rel : Λ → List (G ⊕ G)) (rrel : O → List S × Option (List S)) (h : ℝ) : Prop :=
  ∀ (q : ι → Sample G) (ξ : ι → ℝ), Tendsto ξ f (𝓝 0) →
    (∀ᶠ i in f, expands (q i) h (ξ i)) →
    (∀ l, Tendsto (fun i => Selected.moved (q i) rel l) f (𝓝 0)) →
    Nonempty (FiniteData f R d rrel q)

variable [Finite S] [Finite O]

theorem finite_from_piece (f : Filter ι)
    (R : Rules (Vec m) C B D (G ⊕ G)) (d : S → Fin m → D)
    (rel : Λ → List (G ⊕ G)) (rrel : O → List S × Option (List S))
    {h : ℝ} (model : FiniteInput f R d rel rrel h)
    (F : ∀ i, Tuple.Data (Vec m) C B D (X i) (G ⊕ G) (Y i))
    (word : ι → List S) (idx : ∀ i, List S → X i)
    (hr : ∀ i, rules (F i) = R)
    (hbasis : ∀ i s j l, (F i).row (d s j) l = if j = l then 1 else 0)
    (pair : ∀ i s w, s :: w <:+ word i →
      ∀ j, usesPair (F i) (idx i w) (idx i (s :: w)) (d s j))
    {ξ η δ : ι → ℝ}
    (hξ : Tendsto ξ f (𝓝 0)) (hη : Tendsto η f (𝓝 0))
    (hδ : Tendsto δ f (𝓝 0))
    (piece : ∀ᶠ i in f, Outcome.Piece (F i) (idx i (word i)) rel h (ξ i) (η i) (δ i)) :
    ∀ᶠ i in f, Linearize.ModuleDetected rrel (word i) := by
  choose q x hq using fun i => Selected.select R d (F i) (word i) (idx i) rel h
    (ξ i) (η i) (δ i) (hr i) (hbasis i) (pair i)
  have H := piece.mono hq
  have mov (l : Λ) : Tendsto (fun i => Selected.moved (q i) rel l) f (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη
      (Eventually.of_forall fun i => by unfold Selected.moved; rw [failure_card]; positivity)
      (H.mono fun i hi => hi.2.1 l)
  have hn : Tendsto (fun i => noise m (δ i)) f (𝓝 0) := by
    have ha : Tendsto (fun i => |δ i|) f (𝓝 0) := by simpa using hδ.abs
    simpa only [noise,mul_zero,zero_add] using ha.add (ha.const_mul (2*(m:ℝ)))
  obtain ⟨b⟩ := model q ξ hξ (H.mono fun i hi => hi.1) mov
  letI := b.pm
  letI := b.fin
  have act : LimitAction f (fun i => cost R (q i)) (fun i => (0 : Family m (q i)))
      (fun i => op R d (q i)) rrel := by
    refine ⟨fun i => defect_zero _ _, fun i s => step_zero _ _ _, b.stable, ?_, b.laws⟩
    intro s u v huv
    have hlim := Tendsto.const_mul (2*(m:ℝ)) huv
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i => dist_nonneg)
      (fun i => step_lipschitz _ _ (preserves_signed (q i).keeps) (d s) _ _)
  exact FiniteClusters.recover b.J b.U b.base b.small (fun i z => defect_nn _ _ z)
    b.cutoff b.slack b.mult b.vanishes b.nn b.estimates act hn (fun i => by unfold noise; positivity)
    word x (H.mono fun i hi => hi.2.2.1) (by norm_num : (0:ℝ)<1/8) (H.mono fun i hi => hi.2.2.2)

end Sec5.Selected
