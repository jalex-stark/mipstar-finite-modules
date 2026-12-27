import LeanMipstar.ParRep.L44Main
import LeanMipstar.ParRep.L43Main

/-!
# BVY `prop:local_unitaries` from `lem:unitary_bounds` alone

`NormsAreClose` (`lem:norms-are-close` with an `O(δ^{1/4})` bad fraction) is not provable as
stated; `L43.normsAreClose_weak` proves it with a bad fraction `34 δ^{1/4}/α²`. That weaker count
suffices here, since `δ^{1/4}/α² ≤ δ^{1/16}/α³` for `δ < 1`, `α < 1`.
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace MIPStar

namespace BVY4

namespace L44

open SkewReal BVYStates GammaReal

/-- For `0 ≤ δ < 1` and `0 < α < 1`: `δ^{1/4}/α² ≤ δ^{1/16}/α³`. -/
theorem quarter_le_L44 {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ (1 / 4 : ℝ) / α ^ 2 ≤ δ ^ (1 / 16 : ℝ) / α ^ 3 := by
  have h1 : δ ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1.le (by norm_num) (by norm_num)
  have h2 : α ^ 3 ≤ α ^ 2 := pow_le_pow_of_le_one hα0.le hα1.le (by norm_num)
  calc δ ^ (1 / 4 : ℝ) / α ^ 2 ≤ δ ^ (1 / 16 : ℝ) / α ^ 2 := by gcongr
    _ ≤ δ ^ (1 / 16 : ℝ) / α ^ 3 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hδ0 _) (by positivity) h2

/-- BVY `prop:local_unitaries` (line 895) from `lem:unitary_bounds` (constant `K₁`) and the
proved weak form `L43.normsAreClose_weak` of `lem:norms-are-close` (`K₂ = 34`, bad fraction
`34 δ^{1/4}/α²`), with constant `K = 8 K₁ + 4·34 + 14 √34 + 24`. Same proof as
`localUnitaries_of`; the bad indices of the norms lemma now cost `2·34 δ^{1/4}/α²`. -/
theorem localUnitaries_of_unitaryBounds : UnitaryBounds → LocalUnitaries := by
  rintro ⟨K₁, hK₁, hUB⟩
  set K₂ : ℝ := 34 with hK₂def
  have hK₂ : (0 : ℝ) < K₂ := by norm_num
  refine ⟨8 * K₁ + 4 * K₂ + 14 * √K₂ + 24, by positivity, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ ι _ _ G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym
  obtain ⟨SU, hSUc, hSU⟩ := exists_bad_set_L44
    (hUB X Y A B ι G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym)
  have hNC := L43.normsAreClose_weak X Y A B ι G α x₀ y₀ n C hG hα0 hα1 St hm hW hsym
  unfold L43.l43Cnt at hNC
  obtain ⟨SN, hSNc, hSN⟩ := exists_bad_set_L44 hNC
  set δ := deltaC C G α x₀ y₀ St.corr with hδ
  have hδ0 : 0 ≤ δ := deltaC_nonneg_L44 hG hα0 hα1 hW
  set s := √((Game.eta α)⁻¹) with hs
  set Bd := K₁ * δ ^ (1 / 16 : ℝ) / α ^ (5 / 4 : ℝ) with hBd
  set N₁ := K₂ * δ ^ (1 / 4 : ℝ) / α ^ 2 with hN₁
  set N₂ := K₂ * δ ^ (1 / 4 : ℝ) / α ^ 3 with hN₂
  set Cg := (2 + 2 * s) * Bd + (4 + 2 * α⁻¹) * √N₁ + 2 * s * (1 + α⁻¹) * √N₂ with hCg
  have hBd0 : 0 ≤ Bd := div_nonneg (mul_nonneg hK₁.le (Real.rpow_nonneg hδ0 _))
    (Real.rpow_nonneg hα0.le _)
  have hαi : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hCg0 : 0 ≤ Cg := by
    have := Real.sqrt_nonneg N₁; have := Real.sqrt_nonneg N₂; have := Real.sqrt_nonneg s
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    rw [hCg]; positivity
  have key : ∀ i : COut C, ∃ (U : RR C X Y A B i → X → Matrix.unitaryGroup ι ℂ)
      (V : RR C X Y A B i → Y → Matrix.unitaryGroup ι ℂ),
      ∑ r, lawR G α x₀ y₀ C hG hα0 hα1 St i r * ∑ x, ∑ y, G.μ x y *
        vnorm (((U r x : Matrix ι ι ℂ) ⊗ₖ (V r y : Matrix ι ι ℂ)) *ᵥ
          phiT G α x₀ y₀ C St r x₀ y₀ - phiT G α x₀ y₀ C St r x y) ≤
        (if i ∈ SU ∪ SN then 2 else 0) + Cg +
          4 * tvDist (lawRbot G α x₀ y₀ C hG hα0 hα1 St i) (lawR G α x₀ y₀ C hG hα0 hα1 St i) := by
    intro i
    have htv := tvDist_nonneg (lawRbot G α x₀ y₀ C hG hα0 hα1 St i)
      (lawR G α x₀ y₀ C hG hα0 hα1 St i)
    by_cases hi : i ∈ SU ∪ SN
    · refine ⟨fun _ _ => 1, fun _ _ => 1, ?_⟩
      rw [if_pos hi]
      have := err_le_two_L44 hG hα0 hα1 hW i (fun _ _ => 1) (fun _ _ => 1)
      linarith
    · rw [Finset.mem_union, not_or] at hi
      have hu : _ := by_contra fun h => hi.1 (hSU i h)
      have hn : _ := by_contra fun h => hi.2 (hSN i h)
      obtain ⟨U, V, W, h1, h2, h3⟩ := hu
      obtain ⟨n1, n2⟩ := hn
      refine ⟨U, V, ?_⟩
      rw [if_neg (by rw [Finset.mem_union, not_or]; exact hi), zero_add]
      have := good_i_bound hG hα0 hα1 hW i U V W h1 h2 h3 n1 n2
      linarith
  choose U V hUV using key
  refine ⟨U, V, ?_⟩
  have hle : luErr G α x₀ y₀ C hG hα0 hα1 St (fun i r x => (U i r x : Matrix ι ι ℂ))
      (fun i r y => (V i r y : Matrix ι ι ℂ)) ≤
      avgI C (fun i => (if i ∈ SU ∪ SN then (2 : ℝ) else 0) + Cg +
        4 * tvDist (lawRbot G α x₀ y₀ C hG hα0 hα1 St i) (lawR G α x₀ y₀ C hG hα0 hα1 St i)) :=
    avgI_mono C fun i => hUV i
  rw [avgI_add, avgI_add, avgI_const C hm, avgI_const_mul] at hle
  have htv := avgI_tvDist_lawRbot_lawR (hG := hG) (hα0 := hα0) (hα1 := hα1) hm hW
  have hm0 : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by
    have := Nat.sub_pos_of_lt hm; exact_mod_cast this
  have hite : avgI C (fun i => if i ∈ SU ∪ SN then (2 : ℝ) else 0) ≤
      2 * (K₁ * δ ^ (1 / 16 : ℝ) + K₂ * (δ ^ (1 / 4 : ℝ) / α ^ 2)) := by
    unfold avgI
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, one_div,
      inv_mul_le_iff₀ hm0]
    have hcS : ((SU ∪ SN).card : ℝ) ≤ SU.card + SN.card := by
      exact_mod_cast Finset.card_union_le _ _
    nlinarith
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · have := numerics_L44 hK₁ hK₂ hα0 hα1 hδ0 hδ1
    have hq := quarter_le_L44 hα0 hα1 hδ0 hδ1
    have hq' : K₂ * (δ ^ (1 / 4 : ℝ) / α ^ 2) ≤ K₂ * (δ ^ (1 / 16 : ℝ) / α ^ 3) :=
      mul_le_mul_of_nonneg_left hq hK₂.le
    have hq0 : 0 ≤ K₂ * δ ^ (1 / 4 : ℝ) := mul_nonneg hK₂.le (Real.rpow_nonneg hδ0 _)
    have hR : (8 * K₁ + 4 * K₂ + 14 * √K₂ + 24) * δ ^ (1 / 16 : ℝ) / α ^ 3 =
        (8 * K₁ + 2 * K₂ + 14 * √K₂ + 24) * δ ^ (1 / 16 : ℝ) / α ^ 3 +
          2 * (K₂ * (δ ^ (1 / 16 : ℝ) / α ^ 3)) := by ring
    rw [hR]
    linarith
  · have h2 : luErr G α x₀ y₀ C hG hα0 hα1 St (fun i r x => (U i r x : Matrix ι ι ℂ))
        (fun i r y => (V i r y : Matrix ι ι ℂ)) ≤ 2 := by
      have := avgI_mono C (g := fun _ => (2 : ℝ))
        fun i => err_le_two_L44 hG hα0 hα1 hW i (U i) (V i)
      rw [avgI_const C hm] at this
      exact this
    have hd1 : 1 ≤ δ ^ (1 / 16 : ℝ) := Real.one_le_rpow hδ1 (by norm_num)
    have hα3 : α ^ 3 ≤ 1 := pow_le_one₀ hα0.le hα1.le
    have hα3p : 0 < α ^ 3 := by positivity
    rw [le_div_iff₀ hα3p]
    have hK : 24 ≤ 8 * K₁ + 4 * K₂ + 14 * √K₂ + 24 := by
      have := Real.sqrt_nonneg K₂; linarith
    nlinarith

end L44

end BVY4

end MIPStar
