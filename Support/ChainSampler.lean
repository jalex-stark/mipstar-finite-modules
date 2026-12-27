import Support.ChainLoss

/-!
# Sample the binary checks by original equation

Select the original equation with its given mass. Its final check and
every letter check then have identical conditional weight. This includes
the empty word, for which the final check is always selected.
-/
noncomputable section
namespace Chain

open MIPStar.Connes.AltPort Gadget Finset

variable {L E : Type} (q : E → Word L) (μ : E → ℝ)

/-- Conditional sample count, always positive. -/
def count (e : E) : ℝ := ((q e).letters.length : ℝ) + 1

theorem count_pos (e : E) : 0 < count q e := by unfold count; positivity

def owner : Word.Index q → E := Sum.elim id Sigma.fst

def sample (i : Word.Index q) : ℝ := μ (owner q i) / count q (owner q i)

def rowSum (f : Word.Index q → ℝ) (e : E) :=
  f (.inl e) + ∑ i : Fin (q e).letters.length, f (.inr ⟨e,i⟩)

theorem rowSum_nn {f : Word.Index q → ℝ} (hf : ∀ i, 0 ≤ f i) (e : E) :
    0 ≤ rowSum q f e :=
  add_nonneg (hf _) (sum_nonneg fun _ _ => hf _)

theorem sample_nn (hμ : ∀ e, 0 ≤ μ e) (i : Word.Index q) :
    0 ≤ sample q μ i := div_nonneg (hμ _) (count_pos q _).le

theorem sample_pos (hμ : ∀ e, 0 < μ e) (i : Word.Index q) :
    0 < sample q μ i := div_pos (hμ _) (count_pos q _)

variable [Fintype E]

/-- Law of total expectation for this sampler. The two sums stay over
the actual global and local check types used by the compiler. -/
theorem average (f : Word.Index q → ℝ) :
    (∑ i, sample q μ i * f i) = ∑ e, (μ e / count q e) * rowSum q f e := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [rowSum, mul_add, Finset.mul_sum]
  rfl

omit [Fintype E] in
theorem row_ones (e : E) : rowSum q (fun _ => 1) e = count q e := by
  simp [rowSum, count, add_comm]

theorem sample_sum : ∑ i, sample q μ i = ∑ e, μ e := by
  have h := average q μ (fun _ => 1)
  simp only [mul_one, row_ones, div_mul_cancel₀ _ (count_pos q _).ne'] at h
  exact h

theorem sample_total (htotal : ∑ e, μ e = 1) : ∑ i, sample q μ i = 1 :=
  (sample_sum q μ).trans htotal

/-- Marginalizing back to the original equation recovers precisely its
specified weight, independently of word length. -/
theorem marginal (v : E → ℝ) :
    (∑ i, sample q μ i * v (owner q i)) = ∑ e, μ e * v e := by
  rw [average]
  refine sum_congr rfl fun e _ => ?_
  have he : rowSum q (fun i => v (owner q i)) e = count q e * v e := by
    simp [rowSum, owner, count, add_mul, add_comm]
  rw [he, ← mul_assoc, div_mul_cancel₀ _ (count_pos q _).ne']

theorem total_loss_range {d : ℕ} (hμ : ∀ e, 0 ≤ μ e) (htotal : ∑ e, μ e = 1)
    (u : Word.Label q → UnitaryMatrix d) :
    0 ≤ ∑ i, sample q μ i * loss (Word.split q i) u ∧
    (∑ i, sample q μ i * loss (Word.split q i) u) ≤ 4 := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (sample_nn q μ hμ i) (loss_nn _ _), ?_⟩
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (loss_le (Word.split q i) u) (sample_nn q μ hμ i)
  rwa [← sum_mul, sample_total q μ htotal, one_mul] at h

end Chain
