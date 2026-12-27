import Support.Sec7.Heat
import Support.Sec7.Normalize
import Support.Sec7.Transport

/-! The finite word transfer, specialized to the internal algebra.
Neither a center estimate nor uniform bounds on the piece projections
appear as hypotheses. The same slack applies to permutation transport.
-/
noncomputable section
open Filter Topology Finset
namespace Sec7.Geometry
universe u v
variable {S : Type*} [Fintype S]

section Finite
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
  (B : StarSubalgebra ℂ (Matrix n n ℂ)) (g : S → Matrix n n ℂ)
local notation "M" => Matrix n n ℂ
local notation "Q" => Tr.Q (matrixTrace n)

def initialError := sSup ((cost (matrixTrace n) g) '' {v | units B v})

lemma initial_le (hg : ∀ s, Un (g s)) (v : M) (hv : units B v) :
    cost (matrixTrace n) g v ≤ initialError B g := by
  unfold initialError
  refine le_csSup ?_ ⟨v,hv,rfl⟩
  refine ⟨∑ _ : S, (4:ℝ), ?_⟩
  rintro r ⟨w,hw,rfl⟩
  change units B w at hw
  have hq : Q w = 1 := by rw [Tr.Q, hw.2.left, matrixTrace_one]
  apply sum_le_sum
  intro s _
  refine ((matrixTrace n).minus _ _).trans ?_
  rw [Tr.un_left _ (hg s), Tr.un_right _ (hg s), hq]
  norm_num

lemma initial_nonneg (hg : ∀ s, Un (g s)) : 0 ≤ initialError B g :=
  (cost_nn _ _ _).trans (initial_le B g hg 1 (units_one _))

variable {α I J : Type*} [Fintype α] [Fintype I] [Fintype J]
    (E : Resolution α (Matrix n n ℂ)) (P : Resolution I (Matrix n n ℂ))
    (piece : α → I)

omit [Nonempty n] in
lemma pieces_fixed (ha : Atoms B E) (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (i : I) : Fixed B (P.p i) := by
  classical
  have he : P.p i = ∑ a, if piece a = i then E.p a else 0 := by
    calc
      _ = ∑ a, E.p a * P.p i := by rw [← sum_mul, E.total, one_mul]
      _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        split
        · next h => rw [← h, hle]
        · next h =>
            calc
              _ = E.p a * P.p (piece a) * P.p i := by rw [hle]
              _ = 0 := by rw [mul_assoc, P.orth _ _ h, mul_zero]
  intro v hv
  rw [he, mul_sum, sum_mul]
  exact sum_congr rfl fun a _ => by split <;> simp [ha.central a v hv]

/-- Input for the actual tuple and adjacent-suffix tests. The budget
uses the worst initial energy over the unitary group and the slack
obtained from internality. -/
theorem rounded (ha : Atoms B E) (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (hg : ∀ s, Un (g s)) (w : J → List S) (l : ℕ) (hl : ∀ j, (w j).length ≤ l)
    (ψ : M →+ M) (C η ρ r : ℝ) (hC : 0 ≤ C) (hb : HeatBounds g ψ C η ρ)
    (hleak : 8 * (η + C*initialError B g) + 2 * (l:ℝ)^2 * ρ ≤ r)
    (hbudget :
      let σ := η + C*initialError B g
      (8 * σ + 2 * (l:ℝ)^2 * ρ) +
      2 * (slack B g C + C * (8 * initialError B g +
         2 * ∑ j, cost (matrixTrace n) g (word g (w j))) +
        (72 * σ + 4 * (Fintype.card J:ℝ) * (l:ℝ)^2 * ρ)) +
      (∑ j, Q (word g (w j) * word g (w j) - 1)) / 2 ≤ r) :
    TestBridge.Rounded E P (matrixTrace n) piece (fun j => word g (w j)) r := by
  have hs (b) : units B (P.sign b) := by
    rw [TestBridge.lift_piece_sign E P piece hle]
    exact sign_inside B E ha _
  have he := center_bound B E ha g _ C (approximation_slack B g C hC)
  refine TestBridge.rounded_of_transfer E P _ piece r g hg w l hl (matrixTrace_star n)
    ha.pos hle (units B) _ C hC he hs (fun _ h => h.2)
    (fun v hv i => pieces_fixed B E P piece ha hle i _ hv) ψ
    (η + C*initialError B g) ρ (initialError B g) (fun b => initial_le B g hg _ (hs b))
    ?_ ?_ hleak hbudget
  · intro v hv
    have hvb : Ball v := fun y => ((matrixTrace n).un_left hv.2 y).le
    exact (hb _ hvb).2.1.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (initial_le B g hg v hv) hC))
  · intro v hv
    exact (hb v (fun y => ((matrixTrace n).un_left hv y).le)).2.2

end Finite

section Varying
variable {ι : Type v} {f : Filter ι}
    {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (B : ∀ i, StarSubalgebra ℂ (Matrix (n i) (n i) ℂ))
    (g : ∀ i, S → Matrix (n i) (n i) ℂ)

/-- Reverse inclusion from internality on sequences of unitaries. -/
def CentralInLimit (f : Filter ι) : Prop :=
  ∀ v : ∀ i, Matrix (n i) (n i) ℂ, (∀ i, units (B i) (v i)) →
    Tendsto (fun i => cost (matrixTrace (n i)) (g i) (v i)) f (𝓝 0)

theorem initial_vanishes (hg : ∀ i s, Un (g i s)) (h : CentralInLimit B g f) :
    Tendsto (fun i => initialError (B i) (g i)) f (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have witness (i) : ∃ v, units (B i) v ∧
      (cost (matrixTrace (n i)) (g i) v < ε/2 → initialError (B i) (g i) ≤ ε/2) := by
    by_cases h0 : ∀ v, units (B i) v → cost (matrixTrace (n i)) (g i) v ≤ ε/2
    · refine ⟨1, units_one _, fun _ => csSup_le ⟨_, 1, units_one _, rfl⟩ ?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact h0 _ hv
    · obtain ⟨v,hv⟩ := not_forall.mp h0
      obtain ⟨hu,hc⟩ := Classical.not_imp.mp hv
      exact ⟨v,hu,fun h' => (hc h'.le).elim⟩
  choose v hu hsup using witness
  filter_upwards [(h v hu).eventually (gt_mem_nhds (half_pos he))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (initial_nonneg _ _ (hg i))]
  exact (hsup i hi).trans_lt (half_lt_self he)

/-- The same coordinate errors feed both word rounding and permutation
transport. No polynomial factors enter these two limiting conclusions. -/
theorem qualitative_errors (hg : ∀ i s, Un (g i s))
    (lift : Lifts f B g) (inc : CentralInLimit B g f)
    (ψ : ∀ i, Matrix (n i) (n i) ℂ →+ Matrix (n i) (n i) ℂ)
    {C : ℝ} (hC : 0 ≤ C) {η ρ : ι → ℝ}
    (hb : ∀ i, HeatBounds (g i) (ψ i) C (η i) (ρ i))
    (he : Tendsto η f (𝓝 0)) (hr : Tendsto ρ f (𝓝 0)) :
    Tendsto (fun i => slack (B i) (g i) C) f (𝓝 0) ∧
    Tendsto (fun i => initialError (B i) (g i)) f (𝓝 0) ∧
    Tendsto (fun i => η i + C * initialError (B i) (g i)) f (𝓝 0) := by
  have hi := initial_vanishes B g hg inc
  exact ⟨(center_from_heat g ψ B hC lift hb he hr).1, hi,
    by simpa only [mul_zero, add_zero] using he.add (hi.const_mul C)⟩

end Varying
end Sec7.Geometry
