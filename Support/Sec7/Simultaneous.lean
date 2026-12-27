import Support.Sec7.FromCertificate
import Support.Sec7.Grouping

/-!
A single error tending to zero for all groupings and choices of words,
from the original tests. The dimension and the number of pieces do not
enter the bound. All genuinely growing factors multiply rapid errors.
-/
noncomputable section
open Filter Topology Finset
namespace Sec7.MatrixHeat
open Geometry

universe u v
variable {ι S I J : Type*} {f : Filter ι} {k : ι → ℕ}

lemma scale {a : ι → ℝ} (h : Smooth.Rapid f k a) (p : ℕ) :
    Smooth.Rapid f k (fun i => (k i : ℝ) ^ p * a i) := by
  intro j
  simpa only [pow_add, mul_assoc] using h (j+p)

lemma total_small {X : ι → Type*} [∀ i, Fintype (X i)]
    (x : ∀ i, X i → ℝ) {e : ι → ℝ} (he : Smooth.Rapid f k e)
    (hne : ∀ i, 0 ≤ e i) (p : ℕ) (hp : ∀ i, Fintype.card (X i) ≤ (k i)^p)
    (h : ∀ i j, 0 ≤ x i j ∧ x i j ≤ e i) :
    Tendsto (fun i => ∑ j, x i j) f (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (he p)
  · exact fun i => sum_nonneg fun j _ => (h i j).1
  · intro i
    calc
      _ ≤ ∑ _ : X i, e i := sum_le_sum fun j _ => (h i j).2
      _ = (Fintype.card (X i) : ℝ) * e i := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hp i) (hne i)

variable [Fintype I] [Nonempty I] [Fintype J]
  {m : ι → Type u} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  {R : Set (FreeGroup S)} {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

local notation "M" i => Matrix (m i) (m i) ℂ
local notation "T" i => matrixTrace (m i)

/-- Both the center estimate and simultaneous word rounding on arbitrary
partitions. One may choose the partition after seeing the resolution.
The common bound e controls relators in norm and word tests in squared norm. -/
theorem simultaneous (u : I → FreeGroup S)
    (B : ∀ i, StarSubalgebra ℂ (M i))
    (W : ∀ i, FreeGroup S →* M i) (hW : ∀ i w, Un (W i w))
    (σ : Equiv.Perm I) (hs : ∀ j, u (σ j) = (u j)⁻¹)
    (hz : Certificate.SOS R (Certificate.lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hn : Tendsto k f atTop) {e : ι → ℝ} (he : ∀ i, 0 ≤ e i)
    (hr : Smooth.Rapid f k e)
    (hrel : ∀ i w, w ∈ R → (T i).Q (W i w - 1) ≤ (e i)^2)
    (lift : Lifts f B (fun i j => W i (u j)))
    (inc : CentralInLimit B (fun i j => W i (u j)) f)
    (w : ∀ i, X i → List I) (p : ℕ)
    (hp : ∀ i, Fintype.card (X i) ≤ (k i)^p)
    (hl : ∀ i j, (w i j).length ≤ (k i)^p)
    (tests : ∀ i j, let g := fun s => W i (u s)
                    let a := word g (w i j)
                    cost (T i) g a ≤ e i ∧ (T i).Q (a * a - 1) ≤ e i) :
    let g := fun i j => W i (u j)
    let C := heatConstant κ
    Tendsto (fun i => slack (B i) (g i) C) f (𝓝 0) ∧
    Tendsto (fun i => initialError (B i) (g i)) f (𝓝 0) ∧
    ∃ r : ι → ℝ, Tendsto r f (𝓝 0) ∧ ∀ i, 0 ≤ r i ∧
      ∃ (α : Type u) (_ : Fintype α) (E : Resolution α (M i)),
        Atoms (B i) E ∧ CenterBound E (T i) (g i) (units (B i)) (slack (B i) (g i) C) C ∧
        ∀ (L : Type v) [Fintype L] [DecidableEq L] (piece : α → L),
          TestBridge.Rounded E (Grouping.pieces E piece) (T i) piece
            (fun j => word (g i) (w i j)) (r i) := by
  intro g C
  obtain ⟨η,ρ,_,hρ,hb,hd,ht,ha,atoms⟩ :=
    center_from_certificate u B W hW σ hs hz hk hk' hn he hr hrel lift inc
  let a := fun i => η i + C * initialError (B i) (g i)
  let b := fun i => ((k i : ℝ)^p) ^ 2 * ρ i
  let A := fun i j => word (g i) (w i j)
  let F := fun i => ∑ j, cost (T i) (g i) (A i j)
  let D := fun i => ∑ j, (T i).Q (A i j * A i j - 1)
  have hF : Tendsto F f (𝓝 0) :=
    total_small (fun i j => cost (T i) (g i) (A i j)) hr he p hp
      (fun i j => ⟨cost_nn _ _ _, (tests i j).1⟩)
  have hD : Tendsto D f (𝓝 0) :=
    total_small (fun i j => (T i).Q (A i j * A i j - 1)) hr he p hp
      (fun i j => ⟨(T i).nn _, (tests i j).2⟩)
  have hbn : ∀ i, 0 ≤ b i := by
    intro i
    have h0 : 0 ≤ ρ i := (cost_nn _ _ _).trans ((hb i 0 ball_zero).2.2)
    exact mul_nonneg (sq_nonneg _) h0
  have hbr : Smooth.Rapid f k b := by
    simpa only [b, pow_mul] using scale hρ (p * 2)
  have hsmall : Tendsto b f (𝓝 0) := by simpa using hbr 0
  let c := fun i => (Fintype.card (X i):ℝ) * b i
  have hc : Tendsto c f (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hbr p)
    · exact fun i => mul_nonneg (Nat.cast_nonneg _) (hbn i)
    · exact fun i => mul_le_mul_of_nonneg_right (show (Fintype.card (X i) : ℝ) ≤ (k i : ℝ)^p by exact_mod_cast hp i) (hbn i)
  let leak := fun i => 8 * a i + 2 * b i
  let allErr := fun i => leak i + 2 * (slack (B i) (g i) C +
    C * (8 * initialError (B i) (g i) + 2 * F i) + (72 * a i + 4 * c i)) + D i / 2
  have hleak : Tendsto leak f (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (ha.const_mul 8).add (hsmall.const_mul 2)
  have hall : Tendsto allErr f (𝓝 0) := by
    have h := (hd.add (((ht.const_mul 8).add (hF.const_mul 2)).const_mul C)).add
      ((ha.const_mul 72).add (hc.const_mul 4))
    simpa only [mul_zero, add_zero, zero_div] using
      (hleak.add (h.const_mul 2)).add (hD.div_const 2)
  refine ⟨hd,ht,fun i => max 0 (max (leak i) (allErr i)), ?_, fun i => ⟨le_max_left _ _, ?_⟩⟩
  · simpa using (tendsto_const_nhds (x := (0:ℝ))).max (hleak.max hall)
  obtain ⟨α,inst,E,hE,hcent⟩ := atoms i
  refine ⟨α,inst,E,hE,hcent,?_⟩
  intro L instL dec piece
  have hC : 0 ≤ C := by unfold C heatConstant; positivity
  apply Geometry.rounded (B i) (g i) E _ piece hE (Grouping.inclusion E piece)
    (fun j => hW i (u j)) (w i) _ (hl i) _ _ _ _ _ hC (hb i)
  · simp only [Nat.cast_pow, mul_assoc]
    exact (le_max_left (leak i) (allErr i)).trans (le_max_right _ _)
  · simp only [Nat.cast_pow, mul_assoc]
    exact (le_max_right (leak i) (allErr i)).trans (le_max_right _ _)

end Sec7.MatrixHeat
