import Support.Clusters
import Support.Sec5.Chains
import Support.Sec5.Linearize

/-!
Turn the two finite estimates into the existing exact-module endpoint.
X has the maximum table metric, Y is the image of J in the mean metric.
No ultrafilter, realization of a measure space or completeness hypothesis.
-/
noncomputable section
open Filter Topology Sec5 Sec5.Linearize
namespace FiniteClusters
variable {ι : Type*} {X Y : ι → Type} [∀ i, PseudoMetricSpace (X i)]
  [∀ i, PseudoMetricSpace (Y i)] [∀ i, Finite (Y i)]
  {D : ∀ i, X i → ℝ} {E : ∀ i, Y i → ℝ} {f : Filter ι}
  {δ r K : ℝ} {η : ι → ℝ}

/-- The uniform inequalities needed on a single finite component. -/
structure Bounds {A B : Type} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (d : A → ℝ) (e : B → ℝ) (j : A → B) (u : B → A) (δ r K η : ℝ) : Prop where
  enter : ∀ x, dist x (u (j x)) ≤ K*d x + η
  err : ∀ x, e (j x) ≤ K*d x + η
  leave : ∀ y, d (u y) ≤ K*e y + η
  compare : ∀ y z, dist y z ≤ dist (u y) (u z) ∧ dist (u y) (u z) ≤ K*dist y z
  localBound : ∀ y z, e y ≤ δ → e z ≤ δ → dist y z < r →
    dist y z ≤ 3 * (e y + e z) + η
  improve : ∀ y, e y ≤ δ → ∃ z, e z ≤ e y/2 + η ∧ dist y z ≤ 4 * e y + η

theorem direct (J : ∀ i, X i → Y i) (U : ∀ i, Y i → X i)
    (base : ∀ i, Y i) (hb : ∀ i, E i (base i) ≤ δ)
    (nn : ∀ i x, 0 ≤ D i x) (hd : 0 < δ) (hr : 12*δ < r) (hk : 0 < K)
    (van : Tendsto η f (𝓝 0)) (hn : ∀ i, 0 ≤ η i)
    (bounds : ∀ᶠ i in f, Bounds (D i) (E i) (J i) (U i) δ r K (η i)) :
    ∃ θ, Repair f D θ r := by
  have rp : 0 < r := by linarith
  let q := fun i => net (E i) δ (2*r) (by linarith) (base i) (hb i)
  let p := fun i x => (q i).pick (J i x)
  let R := fun i x => U i (p i x)
  let C := K + 6*K*K
  let a := fun i => (1+7*K)*η i
  have cp : 0 < C := add_pos hk (mul_pos (mul_pos (by norm_num) hk) hk)
  have av : Tendsto a f (𝓝 0) := by
    simpa only [a, mul_zero] using van.const_mul (1+7*K)
  have bv : Tendsto (fun i => (2*K+1)*η i) f (𝓝 0) := by
    simpa only [mul_zero] using van.const_mul (2*K+1)
  let θ := min (δ/2/K) (r/20/C)
  have tp : 0 < θ := lt_min (div_pos (half_pos hd) hk) (div_pos (by linarith) cp)
  have step : ∀ᶠ i in f, ∀ x, D i x ≤ θ →
      D i (R i x) ≤ (2*K+1)*η i ∧ dist x (R i x) ≤ C*D i x + a i := by
    filter_upwards [bounds, van.eventually (gt_mem_nhds (half_pos hd)),
      van.eventually (gt_mem_nhds (show 0 < (r-12*δ)/2 by linarith))] with i b h1 h2
    obtain ⟨near,low,_⟩ := rounding (q i) (by linarith only [h2]) h1.le (hn i)
      b.localBound b.improve
    intro x hx
    have hdx := (le_div_iff₀ hk).mp (hx.trans (min_le_left _ _))
    have hey : E i (J i x) ≤ δ := by linarith only [b.err x, hdx, h1]
    constructor
    · exact (b.leave (p i x)).trans (by
        linarith only [mul_le_mul_of_nonneg_left (low (p i x)) hk.le])
    · refine (dist_triangle x (U i (J i x)) (R i x)).trans ?_
      have h3 := (b.compare (J i x) (p i x)).2.trans
        (mul_le_mul_of_nonneg_left (near _ hey) hk.le)
      unfold C a R
      linarith only [h3, b.enter x, mul_le_mul_of_nonneg_left (b.err x) hk.le]
  have close (x : ∀ i, X i) (hx : Good f D x) : Near f x (fun i => R i (x i)) := by
    have H := ((show Tendsto _ f _ from hx).const_mul C).add av
    rw [mul_zero, zero_add] at H
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [step, Tendsto.eventually hx (gt_mem_nhds tp)] with i st hi
    exact (st _ hi.le).2
  refine ⟨θ, tp, rp, nn, ?_, ?_⟩
  · intro x hx
    refine ⟨fun i => R i (x i), ?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bv
        (Eventually.of_forall fun i => nn i _) (step.mono fun i st => (st _ (hx i)).1)
    · filter_upwards [step, av.eventually (gt_mem_nhds (show 0 < r/20 by linarith))]
        with i st hi
      have hdx := (le_div_iff₀ cp).mp ((hx i).trans (min_le_right _ _))
      linarith only [hdx, (st _ (hx i)).2,hi]
  · intro x y hx hy hxy
    have xx := close x hx
    have yy := close y hy
    have eq : ∀ᶠ i in f, R i (x i) = R i (y i) := by
      filter_upwards [bounds, hxy, xx.lt (show 0 < r/4 by linarith),
        yy.lt (show 0 < r/4 by linarith)] with i b d dx dy
      have h := dist_triangle (R i (x i)) (x i) (R i (y i))
      rw [dist_comm (R i (x i)) (x i)] at h
      have hd' : dist (R i (x i)) (R i (y i)) < r := by
        linarith only [d,dx,dy,h,dist_triangle (x i) (y i) (R i (y i))]
      have le := (b.compare (p i (x i)) (p i (y i))).1.trans_lt hd'
      exact congrArg (fun z : ↥(q i).points => U i z)
        ((q i).sep _ _ (by linarith only [le]))
    have mid : Near f (fun i => R i (x i)) (fun i => R i (y i)) := by
      apply Tendsto.congr' _ (tendsto_const_nhds (x := (0:ℝ)))
      filter_upwards [eq] with i hi
      simp only [hi,dist_self]
    exact xx.trans (mid.trans yy.symm)


theorem recover {S Λ : Type} [Finite S] [Finite Λ] [∀ i, Finite (X i)]
    {o : ∀ i, X i} {T : ∀ i, S → X i → X i} {rel : Λ → List S × Option (List S)}
    (J : ∀ i, X i → Y i) (U : ∀ i, Y i → X i)
    (base : ∀ i, Y i) (hb : ∀ i, E i (base i) ≤ δ)
    (nn : ∀ i x, 0 ≤ D i x) (hd : 0 < δ) (hr : 12*δ < r) (hk : 0 < K)
    (van : Tendsto η f (𝓝 0)) (hn : ∀ i, 0 ≤ η i)
    (bounds : ∀ᶠ i in f, Bounds (D i) (E i) (J i) (U i) δ r K (η i))
    (action : LimitAction f D o T rel)
    {e : ι → ℝ} (he : Tendsto e f (𝓝 0)) (hen : ∀ i, 0 ≤ e i)
    (w : ι → List S) (x : ∀ i, List S → X i)
    (chain : ∀ᶠ i in f, Chain (D i) (T i) (e i) (x i) (w i))
    {c : ℝ} (hc : 0 < c) (signal : ∀ᶠ i in f, c ≤ dist (x i (w i)) (o i)) :
    ∀ᶠ i in f, ModuleDetected rel (w i) := by
  obtain ⟨_,h⟩ := direct J U base hb nn hd hr hk van hn bounds
  exact (h.detect action he hen w x chain hc signal).mono fun i hi =>
    (detected_iff rel (w i)).mp hi

end FiniteClusters
