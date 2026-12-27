import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! A defect-ordered greedy net replaces the equivalence-class argument
of Section 5. All inputs are finite. There is no compactness assumption. -/
noncomputable section
open Finset Filter Topology
namespace Sec5

section Net
variable {X : Type} [PseudoMetricSpace X]

theorem greedy (D : X → ℝ) (r : ℝ) (hr : 0 < r) (s : Finset X) :
    ∃ q ⊆ s, (∀ x ∈ q, ∀ y ∈ q, dist x y < r → x = y) ∧
      ∀ x ∈ s, ∃ y ∈ q, dist x y < r ∧ D y ≤ D x := by
  classical
  induction s using Finset.induction_on_max_value D with
  | h0 => exact ⟨∅, by simp⟩
  | step a s _ hmax ih =>
    obtain ⟨q,sub,sep,cov⟩ := ih
    by_cases h : ∃ y ∈ q, dist a y < r
    · obtain ⟨y,hy,ha⟩ := h
      refine ⟨q, sub.trans (subset_insert _ _), sep, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨y,hy,ha,hmax y (sub hy)⟩
      · exact cov x hx
    · refine ⟨insert a q, insert_subset_insert _ sub, ?_, ?_⟩
      · intro x hx y hy hd
        rcases mem_insert.mp hx with rfl | h1 <;> rcases mem_insert.mp hy with rfl | h2
        · rfl
        · exact (h ⟨y,h2,hd⟩).elim
        · exact (h ⟨x,h1,by rwa [dist_comm]⟩).elim
        · exact sep _ h1 _ h2 hd
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨x,mem_insert_self _ _,by simpa using hr,le_rfl⟩
        · obtain ⟨y,hy,hd,he⟩ := cov x hx
          exact ⟨y,mem_insert_of_mem hy,hd,he⟩

structure Net (D : X → ℝ) (δ γ : ℝ) where
  points : Finset X
  low : ∀ x : ↥points, D x ≤ δ
  sep : ∀ x y : ↥points, dist (x:X) y < γ/2 → x = y
  pick : X → ↥points
  cover : ∀ x, D x ≤ δ → dist x (pick x) < γ/2 ∧ D (pick x) ≤ D x

variable {D : X → ℝ} {δ γ : ℝ}

theorem net_exists [Finite X] (D : X → ℝ) (δ γ : ℝ) (hg : 0 < γ)
    (base : X) (hb : D base ≤ δ) : Nonempty (Net D δ γ) := by
  classical
  letI := Fintype.ofFinite X
  obtain ⟨q,sub,sep,cov⟩ := greedy D _ (half_pos hg) (univ.filter fun x => D x ≤ δ)
  have h (x : X) : ∃ y : ↥q, D x ≤ δ → dist x y < γ/2 ∧ D y ≤ D x := by
    by_cases hx : D x ≤ δ
    · obtain ⟨y,hy,hd,he⟩ := cov x (mem_filter.mpr ⟨mem_univ _,hx⟩)
      exact ⟨⟨y,hy⟩,fun _ => ⟨hd,he⟩⟩
    obtain ⟨z,hz,_⟩ := cov base (mem_filter.mpr ⟨mem_univ _,hb⟩)
    exact ⟨⟨z,hz⟩, fun hy => (hx hy).elim⟩
  choose pick hp using h
  exact ⟨q,fun x => (mem_filter.mp (sub x.property)).2,
    fun x y hd => Subtype.ext (sep x x.property y y.property hd),pick,hp⟩

noncomputable def net [Finite X] (D : X → ℝ) (δ γ : ℝ) (hg : 0 < γ)
    (base : X) (hb : D base ≤ δ) : Net D δ γ := (net_exists D δ γ hg base hb).some

end Net

variable {ι : Type*} {A : ι → Type} [∀ i, PseudoMetricSpace (A i)]
  {f : Filter ι} {D : ∀ i, A i → ℝ} {δ γ : ℝ}

def Good (f : Filter ι) (D : ∀ i, A i → ℝ) (x : ∀ i, A i) :=
  Tendsto (fun i => D i (x i)) f (𝓝 0)

def Near (f : Filter ι) (x y : ∀ i, A i) :=
  Tendsto (fun i => dist (x i) (y i)) f (𝓝 0)

/-- Section 4 is used only on families, including the ones selected
adversarially along the filter. The corrected family has vanishing defect. -/
structure Repair (f : Filter ι) (D : ∀ i, A i → ℝ) (δ γ : ℝ) : Prop where
  pos : 0 < δ
  gap : 0 < γ
  nn : ∀ i x, 0 ≤ D i x
  improve : ∀ x : ∀ i, A i, (∀ i, D i (x i) ≤ δ) →
    ∃ y, Good f D y ∧ ∀ᶠ i in f, dist (x i) (y i) < γ/10
  separate : ∀ x y, Good f D x → Good f D y →
    (∀ᶠ i in f, dist (x i) (y i) < γ/2) → Near f x y

lemma Near.symm {x y : ∀ i, A i} (h : Near f x y) : Near f y x := by
  simpa only [Near, dist_comm (y _) (x _)] using h

lemma Near.trans {x y z : ∀ i, A i} (h : Near f x y) (k : Near f y z) :
    Near f x z := by
  have hh := Tendsto.add h k
  rw [zero_add] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg) (fun i => dist_triangle (x i) (y i) (z i))

lemma Near.lt {x y : ∀ i, A i} (h : Near f x y) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in f, dist (x i) (y i) < r := Tendsto.eventually h (gt_mem_nhds hr)

/-- Turn a statement about all sequences into a simultaneous conclusion.
The index types can grow arbitrarily quickly. -/
theorem uniform {B : ι → Type*} (b : ∀ i, B i) (P : ∀ i, B i → Prop)
    (h : ∀ x : ∀ i, B i, ∀ᶠ i in f, P i (x i)) : ∀ᶠ i in f, ∀ y, P i y := by
  classical
  have hh (i) : ∃ x, P i x → ∀ y, P i y := by
    by_cases hx : ∀ x, P i x
    · exact ⟨b i, fun _ => hx⟩
    obtain ⟨x,hx⟩ := not_forall.mp hx
    exact ⟨x, fun he => (hx he).elim⟩
  choose x hx using hh
  exact (h x).mono hx

namespace Repair
variable (h : Repair f D δ γ) (q : ∀ i, Net (D i) δ γ)

include h in
theorem rounds (x : ∀ i, A i) (hx : Good f D x) :
    Good f D (fun i => (q i).pick (x i)) ∧ Near f x (fun i => (q i).pick (x i)) := by
  have hc := (Tendsto.eventually hx (gt_mem_nhds h.pos)).mono
    (fun i hi => (q i).cover _ (le_of_lt hi))
  have hy : Good f D (fun i => (q i).pick (x i)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
      (Eventually.of_forall fun i => h.nn i _) (hc.mono fun _ hi => hi.2)
  exact ⟨hy,h.separate _ _ hx hy (hc.mono fun _ hi => hi.1)⟩

/- All representatives have vanishing defect. Repair each representative
and round back. Separation from other representatives forces equality. -/
include h in
theorem reps (x : ∀ i, ↥(q i).points) : Good f D (fun i => x i) := by
  obtain ⟨y,hy,hd⟩ := h.improve (fun i => x i) (fun i => (q i).low _)
  obtain ⟨hp,hclose⟩ := h.rounds q y hy
  apply Tendsto.congr' _ hp
  filter_upwards [hd, hclose.lt (half_pos (half_pos h.gap))] with i hi hj
  have he : x i = (q i).pick (y i) := by
    apply (q i).sep
    refine lt_of_le_of_lt (dist_triangle _ (y i) _) ?_
    linarith only [hi,hj,h.gap]
  rw [he]

end Repair
end Sec5
