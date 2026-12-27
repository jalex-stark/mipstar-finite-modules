import Support.Sec7.CutEnergy
import Support.Sec7.Level

/-! Local spectral gap through thresholding and peeling to one partition.
The gap is required only on the finite trajectories that start off
the exceptional neighborhood. The cut is always the ambient cut. -/
noncomputable section
open Finset
namespace Sec7
open Peel

theorem partition_of_local_gap {A X : Type*} [Fintype A] [DecidableEq A]
    [PseudoMetricSpace X] (w : A → A → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (R : Finset A) (K : ℕ) {κ q : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1) (hq : 0 < q)
    (hrow : ∀ i, ∑ j, w i j = q) (hcol : ∀ j, ∑ i, w i j = q)
    (path : ∀ T ⊆ R, T.Nonempty →
      ∃ (x : ℕ → X) (E : ℕ → ℝ) (g : A → ℝ),
        (∀ i ≤ K, 0 ≤ E i) ∧
        (∀ i < K, E (i+1) + dist (x (i+1)) (x i) ^ 2 ≤ E i) ∧
        (∀ i < K, κ * E i ≤ dist (x (i+1)) (x i) ^ 2) ∧
        E 0 ≤ T.card ∧ ∑ i, g i ^ 2 ≤ (T.card : ℝ) ∧
        4 * q * E 0 = cut w T ∧
        (∑ i, (g i - (if i ∈ T then 1 else 0)) ^ 2) = dist (x K) (x 0) ^ 2 ∧
        ∑ i, ∑ j, w i j * (g i - g j) ^ 2 ≤ 4 * q * E K) :
    let r := Real.sqrt (1-κ)
    let h := q / (16 * ((1-r)⁻¹) ^ 2)
    ∃ P : Finset (Finset A), Partitions R P ∧ (∀ J ∈ P, Expands (cut w) h J) ∧
      ∑ J ∈ P, outgoing w J ≤ outgoing w R +
        (4/3) * (16 * q * r ^ K) * (R.card : ℝ) := by
  intro r h
  have hα : 0 ≤ 16 * q * r^K := by unfold r; positivity
  refine directedPeel w hw h _ R hα (Level.improves w hw R _ _ ?_)
  intro T ht hn hcut
  obtain ⟨x, E, g, hp, hl, hgap, he, hg, hc, hd, hgrad⟩ := path T ht hn
  rw [← hc] at hcut
  exact ⟨g, CutEnergy.level_bounds w hw g T x E K hk hk' hq hrow hcol
    hp hl hgap he hg hcut hd hgrad⟩

end Sec7
