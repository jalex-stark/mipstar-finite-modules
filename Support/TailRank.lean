import Support.Tail
import Support.StabCut
import Support.Sec4.Rank
import Support.Sec7.Decompose

/-! Joint choice of the sampling scale from *both* lazy spectral certificates.
The degree of the large graph cancels. Any common polynomial bound for
the two inverse gaps is enough, with no bound on transport word lengths.
-/
noncomputable section
open Sec7.Decompose
namespace RankTail

def geom (k : ℝ) := (1 - Real.sqrt (1-k))⁻¹

lemma geom_bounds {k T : ℝ} (hk : 0 < k) (hl : k ≤ 1) (ht : 1 ≤ T*k) :
    0 < geom k ∧ geom k ≤ 2*T := by
  have hr := Real.sq_sqrt (sub_nonneg.mpr hl)
  have hi : k/2 ≤ 1 - Real.sqrt (1-k) := by
    nlinarith only [hr, sq_nonneg (1-Real.sqrt (1-k))]
  have hp := (half_pos hk).trans_le hi
  have ht' : 0 ≤ T := by nlinarith [hk,ht]
  unfold geom
  refine ⟨inv_pos.mpr hp,(inv_le_iff_one_le_mul₀ hp).mpr ?_⟩
  linarith only [ht,mul_le_mul_of_nonneg_left hi ht']

lemma rate_eq (G : Type) [Fintype G] [Nonempty G] (k b : ℝ) :
    rate G (expansionRate G k) b = (32768/3) * geom k ^ 2 * b := by
  have hn : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  unfold rate expansionRate degree geom
  rw [Fintype.card_sum, Nat.cast_add, ← two_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  ring

theorem choose_scale (G : Type) [Fintype G] [Nonempty G] {m : ℕ} {k l T : ℝ}
    (hk : 0 < k) (hk' : k ≤ 1) (hl : 0 < l) (hl' : l ≤ 1)
    (ht : 1 ≤ T*k) (hu : 1 ≤ T*l)
    (enough : 72 * (16777216*T^4)^2 ≤ N m) :
    ∃ b : ℝ, 0 < b ∧ 72 ≤ N m * b^2 ∧
      rate G (expansionRate G k) b ≤ 1/2 ∧
      6 * Stabilizer.cost l * rate G (expansionRate G k) b ≤ 1/2 := by
  have ht0 : 0 ≤ T := by nlinarith [hk,ht]
  have ht1 : 1 ≤ T := by nlinarith only [hk',ht0,ht]
  have ht2 : 1 ≤ T^2 := one_le_pow₀ ht1
  have tp : 0 < T := zero_lt_one.trans_le ht1
  let b := (16777216*T^4)⁻¹
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨kg,kb⟩ := geom_bounds hk hk' ht
  obtain ⟨lg,lb⟩ := geom_bounds hl hl' hu
  have cost : Stabilizer.cost l ≤ 16 * T^2 := by
    change 4 * geom l ^ 2 ≤ _
    nlinarith only [pow_le_pow_left₀ lg.le lb 2]
  have size : 72 ≤ N m * b^2 := by
    unfold b
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact enough
  have ratebound : rate G (expansionRate G k) b ≤ (131072/3) * T^2 * b := by
    rw [rate_eq]
    apply mul_le_mul_of_nonneg_right _ bp.le
    nlinarith only [pow_le_pow_left₀ kg.le kb 2]
  have strong : 6 * (16*T^2) * rate G (expansionRate G k) b ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left ratebound (by positivity : 0 ≤ (6:ℝ)*(16*T^2))).trans ?_
    unfold b
    field_simp
    norm_num
  have nr : 0 ≤ rate G (expansionRate G k) b := by rw [rate_eq]; positivity
  refine ⟨b,bp,size,?_,?_⟩
  · exact (le_mul_of_one_le_left nr (by linarith only [ht2] : 1 ≤ 6*(16*T^2))).trans strong
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost
      (by norm_num : (0:ℝ) ≤ 6)) nr).trans strong

end RankTail
