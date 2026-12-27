import Support.Sec5.Descend

/-! Round edges uniformly before the exact induction on an unbounded word. -/
noncomputable section
open Filter Topology
namespace Sec5
variable {ι : Type*} {S Λ : Type} {A : ι → Type} [∀ i, PseudoMetricSpace (A i)]
  {f : Filter ι} {D : ∀ i, A i → ℝ} {δ γ : ℝ}
  {o : ∀ i, A i} {T : ∀ i, S → A i → A i} {rel : Λ → List S × Option (List S)}

def Edge {X : Type} [PseudoMetricSpace X] (d : X → ℝ) (t : X → X)
    (e : ℝ) (x y : X) := d x ≤ e ∧ d y ≤ e ∧ dist (t x) y ≤ e

def Chain {X : Type} [PseudoMetricSpace X] (d : X → ℝ) (t : S → X → X)
    (e : ℝ) (a : List S → X) : List S → Prop
  | [] => d (a []) ≤ e
  | s::w => Edge d (t s) e (a w) (a (s::w)) ∧ Chain d t e a w

theorem Chain.top {X : Type} [PseudoMetricSpace X] {d : X → ℝ} {t : S → X → X}
    {e : ℝ} {a : List S → X} {w : List S} (h : Chain d t e a w) : d (a w) ≤ e := by
  cases w with
  | nil => exact h
  | cons s w => exact h.1.2.1

theorem Chain.decode {X Q : Type} [PseudoMetricSpace X] {d : X → ℝ} {t : S → X → X}
    {e : ℝ} {a : List S → X} {w : List S} (h : Chain d t e a w)
    (pick : X → Q) (action : S → Q → Q)
    (step : ∀ s x y, Edge d (t s) e x y → action s (pick x) = pick y) :
    eval action w (pick (a [])) = pick (a w) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change action s (eval action w _) = _
    rw [ih h.2]
    exact step _ _ _ h.1

namespace Repair
variable (h : Repair f D δ γ) (q : ∀ i, Net (D i) δ γ) (a : LimitAction f D o T rel)
  {e : ι → ℝ}

include h a in
theorem exact_edge (s : S) (x y : ∀ i, A i) (hx : Good f D x) (hy : Good f D y)
    (ht : Near f (fun i => T i s (x i)) y) :
    ∀ᶠ i in f, rounded q T i s ((q i).pick (x i)) = (q i).pick (y i) := by
  obtain ⟨hg,hp⟩ := h.rounds q x hx
  apply h.agree q (fun i => rounded q T i s ((q i).pick (x i))) (fun i => (q i).pick (y i))
  exact ((h.rounds q _ (a.stable s _ hg)).2.symm.trans
    (a.congr s _ _ hp.symm)).trans (ht.trans (h.rounds q _ hy).2)

include h a in
theorem all_edges [Finite S] (he : Tendsto e f (𝓝 0)) (hen : ∀ i, 0 ≤ e i) :
    ∀ᶠ i in f, ∀ s x y, Edge (D i) (T i s) (e i) x y →
      rounded q T i s ((q i).pick x) = (q i).pick y := by
  apply eventually_all.mpr
  intro s
  let B := fun i => {p : A i × A i // Edge (D i) (T i s) (e i) p.1 p.2}
  let b (i : ι) : B i := ⟨(o i,o i),by simp [Edge,a.zero,a.fixed,hen]⟩
  have hh : ∀ᶠ i in f, ∀ p : B i, rounded q T i s ((q i).pick p.val.1) =
      (q i).pick p.val.2 := by
    apply uniform b
    intro p
    apply h.exact_edge q a s (fun i => (p i).val.1) (fun i => (p i).val.2)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun i => h.nn _ _) (fun i => (p i).property.1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun i => h.nn _ _) (fun i => (p i).property.2.1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun i => dist_nonneg) (fun i => (p i).property.2.2)
  exact hh.mono fun i hi x y hy => hi ⟨(x,y),hy⟩

include h a in
/-- No comparison of the length of w i with the rate of convergence is needed. -/
theorem detect [Finite S] [Finite Λ] [∀ i, Finite (A i)]
    (he : Tendsto e f (𝓝 0)) (hen : ∀ i, 0 ≤ e i)
    (w : ι → List S) (x : ∀ i, List S → A i)
    (chain : ∀ᶠ i in f, Chain (D i) (T i) (e i) (x i) (w i))
    {c : ℝ} (hc : 0 < c) (signal : ∀ᶠ i in f, c ≤ dist (x i (w i)) (o i)) :
    ∀ᶠ i in f, Detected rel (w i) := by
  let p := fun i => net (D i) δ γ h.gap (o i) (by rw [a.zero]; exact h.pos.le)
  have top : Good f D (fun i => x i (w i)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun i => h.nn _ _) (chain.mono fun _ hi => hi.top)
  filter_upwards [h.descend p a,h.all_edges p a he hen,chain,signal,
    (h.rounds p _ top).2.lt (half_pos hc), (h.base_near p a).symm.lt (half_pos hc)]
    with i laws edges hch sig hx ho
  refine ⟨Point p i,inferInstance,rounded p T i,base p o i,laws,(p i).pick (x i []),?_⟩
  rw [hch.decode (p i).pick (rounded p T i) edges]
  intro heq
  have ht := dist_triangle (x i (w i)) ((p i).pick (x i (w i))).val (o i)
  rw [heq] at ht hx
  exact (not_lt_of_ge sig) (ht.trans_lt (by linarith only [hx,ho]))

end Repair
end Sec5
