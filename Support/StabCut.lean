import Support.Sec7.LocalGap
import Support.Sec7.Complete

/-!
Finite stabilizer correction. Before smoothing remove the K-neighborhood of
the finite exceptional set of the lifted subgroup identity. The ordinary
counting estimates of Section 7 then apply exactly at all times through K.
In contrast to peeling, the starting set may have an arbitrary cut size.
-/
noncomputable section
open Finset Sec7 Sec7.LocalGap Sec7.Certificate
open scoped symmDiff
namespace Stabilizer

def cost (κ : ℝ) := 4 * ((1 - Real.sqrt (1-κ))⁻¹)^2
theorem cost_nn (κ : ℝ) : 0 ≤ cost κ := by unfold cost; positivity

variable {A S I J : Type*} [Fintype A] [DecidableEq A]

/-- Charging any mismatch against its squared displacement works regardless
of whether the original boundary was small. -/
theorem threshold_dist (T : Finset A) (g : EuclideanSpace ℝ A) (t : ℝ)
    (ht : 1/4 ≤ t) (ht' : t < 1/2) :
    (((Level.above (fun x => g x ^ 2) t ∆ T).card) : ℝ) ≤
    16 * dist g (indicator T) ^ 2 := by
  rw [← indicator_distance, mul_sum]
  let U := Level.above (fun x => g x ^ 2) t ∆ T
  have card : (U.card : ℝ) = ∑ x, if x ∈ U then (1:ℝ) else 0 := by
    have e : univ.filter (fun x => x ∈ U) = U := by ext; simp
    rw [← sum_filter,e]
    simp
  rw [card]
  apply sum_le_sum
  intro x _
  split
  · next hx =>
      simp only [U, mem_symmDiff, Level.above, mem_filter, mem_univ, true_and] at hx
      rcases hx with ⟨hz,hn⟩|⟨hy,hz⟩
      · rw [if_neg hn,sub_zero]
        linarith only [ht,hz]
      · rw [if_pos hy]
        linarith only [le_of_not_gt hz,ht',sq_nonneg (g x - 2/3)]
  · exact mul_nonneg (by norm_num) (sq_nonneg _)

omit [Fintype A] in
theorem removed_dist (T B U : Finset A) :
    ((U ∆ T).card : ℝ) ≤ ((U ∆ (T \ B)).card : ℝ) + (B.card : ℝ) := by
  have sub : U ∆ T ⊆ (U ∆ (T \ B)) ∪ B := by
    intro x
    by_cases hx : x ∈ B
    · exact fun _ => mem_union_right _ hx
    · simp [mem_symmDiff, hx]
  exact_mod_cast ((card_le_card sub).trans (card_union_le _ _))

omit [Fintype A] in
/-- Removing B changes each generator's cut by at most twice |B|. -/
theorem removed_cut (p : Equiv.Perm A) (T B : Finset A) :
    Complete.displacement p (T \ B) ≤ Complete.displacement p T + 2 * B.card := by
  have sub : (T \ B).image p ∆ (T \ B) ⊆ (T.image p ∆ T) ∪ (B.image p ∪ B) := by
    intro x hx
    by_cases hb : x ∈ B.image p ∪ B
    · exact mem_union_right _ hb
    simp only [mem_union, not_or] at hb
    have ht : x ∈ (T \ B).image p ↔ x ∈ T.image p := by
      constructor
      · rintro h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem _ (mem_sdiff.mp hy).1
      · rintro h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hy,fun h => hb.1 (mem_image_of_mem _ h)⟩)
    apply mem_union_left
    simpa only [mem_symmDiff,ht, mem_sdiff,hb.2,not_false_eq_true,and_true] using hx
  have ht := (card_le_card sub).trans (card_union_le _ _)
  have hb : (B.image p ∪ B).card ≤ 2 * B.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  unfold Complete.displacement
  exact_mod_cast ht.trans (Nat.add_le_add_left hb _)

variable [Fintype I] [Nonempty I] [Fintype J]
    (π : FreeGroup S →* Equiv.Perm A) (u : I → FreeGroup S)
    (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    {R : Set (FreeGroup S)} {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

include hs in
/-- The level set has small displacement under each generator with a
uniform coefficient 4 C² against the largest input bit displacement. -/
theorem clean (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (T : Finset A) (K : ℕ) (d : ℝ)
    (hT : T ⊆ univ \ hood π u (bad π R (residual R (lazyD u) κ z)) K)
    (hd : ∀ i, Complete.displacement (π (u i)) T ≤ d) :
    ∃ U : Finset A, ((U ∆ T).card : ℝ) ≤ cost κ * d ∧
      ∀ i, Complete.displacement (π (u i)) U ≤
        16 * (Fintype.card I : ℝ) * Real.sqrt (1-κ)^K * T.card := by
  let x := heat π u T
  let E := fun i => energy π u (x i)
  let g := x K
  let q : ℝ := Fintype.card I
  let r := Real.sqrt (1-κ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hp := energy_drop π u σ hs T
  obtain ⟨decay,move⟩ := CutEnergy.local_smoothing x E K hk hk'
    (fun i _ => hp.nonneg i) (fun i _ => hp.drop i)
    (fun i hi => heat_gap π u σ hs hz T K hT i hi.le)
  have h0 : E 0 ≤ T.card :=
    (lazy_form (act_iso π) u (indicator T)).2.trans_eq (indicator_norm T)
  have h1 : E K ≤ r ^ (2*K) * (T.card : ℝ) := by
    unfold r
    rw [pow_mul, Real.sq_sqrt (sub_nonneg.mpr hk')]
    exact decay.trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg (sub_nonneg.mpr hk') _))
  have h2 : ∑ a, g a ^ 2 ≤ (T.card : ℝ) := by
    rw [← count_norm]
    exact heat_norm π u σ hs T K
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*q by positivity)
  rw [← mul_assoc] at h3
  have hv := CutEnergy.cut_energy (weight π u) (weight_nn π u) (fun a => g a) T K
    hq.le (show 0 ≤ r from Real.sqrt_nonneg _) (row π u) (col π u) h2
    ((edge_energy π u g).le.trans h3)
  obtain ⟨t,ht,ht',hc⟩ := Level.coarea (weight π u) (weight_nn π u)
    (fun a => g a ^ 2) (1/4) (1/2) (by norm_num)
  let U := Level.above (fun a => g a ^ 2) t
  refine ⟨U, (threshold_dist T g t ht ht').trans ?_, ?_⟩
  · have hcut : 4*q*E 0 ≤ q*d := by
      have h := cut_energy π u T
      change 4*q*E 0 = Peel.cut (Complete.arcs (fun i => π (u i))) T at h
      rw [h, Complete.cut_displacement]
      exact (sum_le_sum (fun i _ => hd i)).trans_eq (by simp [q])
    have hd0 : 4*E 0 ≤ d := by
      apply le_of_mul_le_mul_left _ hq
      linarith only [hcut]
    have hs2 := pow_le_pow_left₀ dist_nonneg move 2
    rw [div_eq_mul_inv, mul_pow, Real.sq_sqrt (show 0 ≤ E 0 from hp.nonneg 0)] at hs2
    change 16 * dist (x K) (x 0) ^ 2 ≤ _
    unfold cost
    linarith only [hs2,mul_le_mul_of_nonneg_right hd0
      (sq_nonneg ((1 - Real.sqrt (1-κ))⁻¹))]
  · intro i
    have hle : Complete.displacement (π (u i)) U ≤ Peel.cut (weight π u) U := by
      change _ ≤ Peel.cut (Complete.arcs (fun i => π (u i))) U
      rw [Complete.cut_displacement]
      exact single_le_sum (f := fun i => Complete.displacement (π (u i)) U)
        (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
    apply hle.trans
    have hh : Peel.cut (weight π u) U * (1/2 - 1/4) ≤ 4 * q * r^K * T.card :=
      hc.trans hv
    change _ ≤ 16 * q * r^K * T.card
    linarith only [hh]

include hs in
/-- Quantitative statement for every bit, including inputs supported
entirely inside the exceptional set. -/
theorem finite (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1)
    (T : Finset A) (K : ℕ) (d : ℝ)
    (hd : ∀ i, Complete.displacement (π (u i)) T ≤ d) :
    ∃ U : Finset A, ((U ∆ T).card : ℝ) ≤ cost κ * d +
        (2 * cost κ + 1) * (((Fintype.card I : ℝ) + 1)^K *
          (bad π R (residual R (lazyD u) κ z)).card) ∧
      ∀ i, Complete.displacement (π (u i)) U ≤
        16 * (Fintype.card I : ℝ) * Real.sqrt (1-κ)^K * Fintype.card A := by
  let B := hood π u (bad π R (residual R (lazyD u) κ z)) K
  have hT : T \ B ⊆ univ \ B :=
    fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
  obtain ⟨U,hc,hu⟩ := clean π u σ hs hz hk hk' (T \ B) K (d + 2*B.card) hT
    (fun i => (removed_cut (π (u i)) T B).trans (add_le_add_left (hd i) _))
  refine ⟨U, (removed_dist T B U).trans ?_, fun i => (hu i).trans ?_⟩
  · have hb : (B.card : ℝ) ≤ ((Fintype.card I : ℝ) + 1)^K *
        (bad π R (residual R (lazyD u) κ z)).card := by
      exact_mod_cast hood_card π u (bad π R (residual R (lazyD u) κ z)) K
    have hcoef : 0 ≤ 2 * cost κ + 1 := by have := cost_nn κ; positivity
    linarith only [hc,mul_le_mul_of_nonneg_left hb hcoef]
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

end Stabilizer
