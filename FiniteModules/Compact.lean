import FiniteModules.Tests

/-! Extract finite relator tests directly for suffix tables. The error
tolerance and the finite set are chosen *before* the word. The filter
has independent precision and finite-set coordinates. An individual
relation need only be enforced eventually. -/
noncomputable section
namespace FiniteModules.Suffix
open Filter Topology Sec7 Sec7.Counting Sec7.TestBridge Sec5 Sec5.Tables Sec5.Selected
open Sec5.Linearize Improve.Bit.Canonical

variable {m : ℕ} {S O Ω Λ : Type} [Fintype S] [Finite O] (a : Index m)
    (eqs : O → List S × Option (List S)) (r : Ω → List (Symbols m S))
    (h : ℝ)

def Enough (rel : Λ → List (Symbols m S)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (w : List S) (ξ η δ : ℝ),
    ξ ≤ ε → η ≤ ε → noise m δ ≤ ε →
    Outcome.Piece (table a w) (indexOf w w) rel h ξ η δ → ModuleDetected eqs w

def Checks (s : Finset Ω) (ε : ℝ) :=
  ∀ (q : Sample (Letter m S)) (w : List S) (x : List S → Family m q),
    expands q h ε → (∀ j ∈ s, Selected.moved q r j ≤ ε) →
    Chain (Selected.cost (test S a) q) (op (test S a) input q) ε x w →
    1/8 ≤ dist (x w) 0 → ModuleDetected eqs w

/-- The directed analogue of the final recovery in Sec5.Selected.finite_from_piece.
Each member of the net may come from a different finite list and a different word. -/
theorem compact (model : FiniteInput (atTop : Filter (ℕ × Finset Ω))
    (test S a) input r eqs h) : ∃ s : Finset Ω, ∃ ε : ℝ, 0 < ε ∧ Checks a eqs r h s ε := by
  classical
  unfold Checks
  by_contra! bad
  let e := fun i : ℕ × Finset Ω => 1 / ((i.1:ℝ)+1)
  have pos (i) : 0 < e i := by unfold e; positivity
  have fst : Tendsto (Prod.fst : ℕ × Finset Ω → ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop (n,(∅ : Finset Ω))).mono fun _ hi => hi.1
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp fst
  choose q w x ex mov chain sig fail using fun i : ℕ × Finset Ω => bad i.2 (e i) (pos i)
  have every (j : Ω) : Tendsto (fun i => Selected.moved (q i) r j) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
    · filter_upwards with i
      unfold Selected.moved
      rw [failure_card]
      positivity
    filter_upwards [eventually_ge_atTop ((0:ℕ),({j} : Finset Ω))] with i hi
    exact mov i j (Finset.singleton_subset_iff.mp hi.2)
  obtain ⟨b⟩ := model q e lim (Eventually.of_forall ex) every
  letI := b.pm
  letI := b.fin
  let R := test S a
  have act : LimitAction atTop (fun i => Selected.cost R (q i))
      (fun i => (0 : Family m (q i))) (fun i => op R input (q i)) eqs := by
    refine ⟨fun i => defect_zero _ _, fun i s => step_zero _ _ _, b.stable, ?_, b.laws⟩
    intro s u v huv
    have hlim := Tendsto.const_mul (2*(m:ℝ)) huv
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun i => dist_nonneg)
      (fun i => step_lipschitz _ _ (preserves_signed (q i).keeps) (input s) _ _)
  have detected := FiniteClusters.recover b.J b.U b.base b.small (fun i z => defect_nn _ _ z)
    b.cutoff b.slack b.mult b.vanishes b.nn b.estimates act lim (fun i => (pos i).le)
    w x (Eventually.of_forall chain) (by norm_num : (0:ℝ)<1/8) (Eventually.of_forall sig)
  obtain ⟨i,hi⟩ := detected.exists
  exact fail i hi

omit [Fintype S] in
lemma chain_mono {X : Type} [PseudoMetricSpace X] {d : X → ℝ} {t : S → X → X}
    {e ε : ℝ} (he : e ≤ ε) {x : List S → X} {w : List S} (h : Chain d t e x w) :
    Chain d t ε x w := by
  induction w with
  | nil => exact (show d (x []) ≤ e from h).trans he
  | cons s w ih =>
    exact ⟨⟨h.1.1.trans he,h.1.2.1.trans he,h.1.2.2.trans he⟩,ih h.2⟩

omit [Finite O] in
/-- A larger list can change order and include duplicates. -/
theorem enough {s : Finset Ω} {ε : ℝ} (pos : 0 < ε) (ok : Checks a eqs r h s ε)
    (rel : Λ → List (Symbols m S)) (covers : ∀ j ∈ s, ∃ l, rel l = r j) :
    Enough a eqs h rel := by
  refine ⟨ε,pos,?_⟩
  intro w ξ η δ hξ hη hδ piece
  obtain ⟨q,x,imp⟩ := Selected.select (test S a) input (table a w) w (indexOf w)
    rel h ξ η δ rfl (fun _ _ _ => rfl) (adjacent a w)
  obtain ⟨ex,mv,chain,sig⟩ := imp piece
  refine ok q w x ?_ ?_ (chain_mono hδ chain) sig
  · intro Z hZ
    exact (sub_le_sub_left hξ _).trans (ex Z hZ)
  · intro j hj
    obtain ⟨l,hl⟩ := covers j hj
    apply le_trans _ hη
    have p := mv l
    unfold Selected.moved relOK at p ⊢
    rw [hl] at p
    exact p

omit [Finite O] in
theorem eventual {ι : Type} {f : Filter ι} {rel : Λ → List (Symbols m S)}
    (ok : Enough a eqs h rel) {ξ η δ : ι → ℝ} {w : ι → List S}
    (hξ : Tendsto ξ f (𝓝 0)) (hη : Tendsto η f (𝓝 0)) (hδ : Tendsto δ f (𝓝 0))
    (piece : ∀ᶠ i in f, Outcome.Piece (table a (w i)) (indexOf (w i) (w i)) rel h
      (ξ i) (η i) (δ i)) : ∀ᶠ i in f, ModuleDetected eqs (w i) := by
  obtain ⟨ε,pos,test⟩ := ok
  have hn : Tendsto (fun i => noise m (δ i)) f (𝓝 0) := by
    have ha : Tendsto (fun i => |δ i|) f (𝓝 0) := by simpa using hδ.abs
    simpa only [noise,mul_zero,zero_add] using ha.add (ha.const_mul (2*(m:ℝ)))
  filter_upwards [hξ.eventually (ge_mem_nhds pos),hη.eventually (ge_mem_nhds pos),
    hn.eventually (ge_mem_nhds pos),piece] with i u v t p
  exact test (w i) _ _ _ u v t p

end FiniteModules.Suffix
