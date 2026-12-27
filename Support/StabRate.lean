import Support.StabCut
import Support.Sec5.Tables

/-!
A single correction operation on each graph, with errors uniform over all
input bits. It minimizes the larger of the two positive excesses in the
desired estimates. This avoids making any rate or cofinality assumption on
the underlying filter. The bad set is computed in the ambient presentation.
-/
noncomputable section
open Finset Filter Topology Sec7 Sec7.LocalGap Sec7.Certificate Sec5.Tables
open scoped symmDiff
namespace Stabilizer

section Single
variable {A S I J : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype I] [Nonempty I] [Fintype J]
    (π : FreeGroup S →* Equiv.Perm A) (u : I → FreeGroup S)

def moved (T : Finset A) :=
  worst fun i => Complete.displacement (π (u i)) T / Fintype.card A

omit [Nonempty A] in
theorem moved_nn (T : Finset A) : 0 ≤ moved π u T := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (div_nonneg (show 0 ≤ Complete.displacement (π (u i)) T from Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).trans
    (le_worst (fun j => Complete.displacement (π (u j)) T / Fintype.card A) i)

def objective (κ : ℝ) (T U : Finset A) := max (moved π u U)
  ((((U ∆ T).card : ℝ) / Fintype.card A) - cost κ * moved π u T)

def response (κ : ℝ) (T : Finset A) : Finset A :=
  (exists_min_image univ (objective π u κ T) univ_nonempty).choose

omit [Nonempty A] in
theorem minimal (κ : ℝ) (T U : Finset A) :
    objective π u κ T (response π u κ T) ≤ objective π u κ T U :=
  (exists_min_image univ (objective π u κ T) univ_nonempty).choose_spec.2 _ (mem_univ _)

def rate (κ : ℝ) := worst fun T => objective π u κ T (response π u κ T)

omit [Nonempty A] in
theorem response_spec (κ : ℝ) (T : Finset A) :
    moved π u (response π u κ T) ≤ rate π u κ ∧
      (((response π u κ T ∆ T).card : ℝ) / Fintype.card A)
        ≤ cost κ * moved π u T + rate π u κ := by
  have h := le_worst (fun Y => objective π u κ Y (response π u κ Y)) T
  change objective π u κ T (response π u κ T) ≤ rate π u κ at h
  have hs := max_le_iff.mp h
  exact ⟨hs.1, by linarith only [hs.2]⟩

omit [Nonempty A] in
theorem rate_nn (κ : ℝ) : 0 ≤ rate π u κ :=
  (moved_nn π u _).trans (response_spec π u κ ∅).1

variable (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    {R : Set (FreeGroup S)} {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

include hs in
theorem rate_estimate (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (K : ℕ) :
    rate π u κ ≤ max (16 * (Fintype.card I : ℝ) * Real.sqrt (1-κ)^K)
      ((2 * cost κ + 1) * ((Fintype.card I : ℝ) + 1)^K *
        (((bad π R (residual R (lazyD u) κ z)).card : ℝ) / Fintype.card A)) := by
  apply worst_le
  intro T
  have hp : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd (i : I) : Complete.displacement (π (u i)) T ≤ moved π u T * Fintype.card A :=
    (div_le_iff₀ hp).mp (le_worst (fun j =>
      Complete.displacement (π (u j)) T / Fintype.card A) i)
  obtain ⟨U,hc,hu⟩ := finite π u σ hs hz hk hk' T K _ hd
  refine (minimal π u κ T U).trans (max_le_max (worst_le ?_) ?_)
  · exact fun i => (div_le_iff₀ hp).mpr (hu i)
  · rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,mul_assoc _ (_ / _) _,
      div_mul_cancel₀ _ hp.ne']
    linarith only [hc]

end Single

section Across
variable {ι A S I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {X : ι → Type} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    {f : Filter ι} (π : ∀ n, FreeGroup S →* Equiv.Perm (X n))
    (u : I → FreeGroup S) (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    {R : Set (FreeGroup S)} {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

include hs in
theorem rate_zero (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    {δ : ι → ℕ} (he : Tendsto (fun n => (δ n : ℝ) / Fintype.card (X n)) f (𝓝 0))
    (hr : ∀ n v, v ∈ R → LocalGap.err (π n v) 1 ≤ δ n) :
    Tendsto (fun n => rate (π n) u κ) f (𝓝 0) := by
  let F := residual R (lazyD u) κ z
  have hbad : Tendsto (fun n => ((bad (π n) R F).card : ℝ) / Fintype.card (X n))
      f (𝓝 0) := by
    have hs0 := he.const_mul ((proofCount R F):ℝ)
    rw [mul_zero] at hs0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs0
      (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    intro n
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast bad_card (π n) (hr n) F)
      (Nat.cast_nonneg _)
  have hpow : Tendsto (fun K : ℕ => 16 * (Fintype.card I : ℝ) * Real.sqrt (1-κ)^K)
      atTop (𝓝 0) := by
    have hq : Real.sqrt (1-κ) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hq
      ).const_mul (16 * (Fintype.card I : ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
  have hb := hbad.const_mul ((2 * cost κ + 1) * ((Fintype.card I : ℝ) + 1)^K)
  rw [mul_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (rate_nn _ _ _)]
  exact (rate_estimate (π n) u σ hs hz hk hk' K).trans_lt (max_lt hK hn)

end Across
end Stabilizer
