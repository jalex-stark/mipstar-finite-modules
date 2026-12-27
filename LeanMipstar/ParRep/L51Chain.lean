import LeanMipstar.ParRep.L51Quantum

/-!
# The classical chain of BVY `lem:anchorpr_main_lemma` (lines 1648–1703)

In the abstract `SkewSetup` of `lem:classical_skew`, with `R = R_{-i}` and `Q = (X_i, Y_i)`:
`‖μ_Q P_{R|W} - P_{Q R|W}‖ ≤ ‖P_{Ω_i|W} P_{R|⊥,⊥,W} - P_{Ω_i R|W}‖
  + ‖μ_Q P_{R|⊥,⊥,W} - μ_Q P_{R|Q,W}‖ + ‖P_{Ω_i Q_i|W} - μ_{Ω Q}‖`,
the three terms of items 3, 4 and 1 of `lem:classical_skew`. This is the classical half of the
proof at lines 1680–1703 (the paper's `P_{R|W} P_{XY} ≈ P_{XYR|W}`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

namespace L51

open Skew Skew.SkewSetup

section Generic

variable {F G : Type*} [Fintype F] [Fintype G]

/-- Data processing for the second-coordinate marginal:
`‖∑_f P(f,·) - ∑_f P'(f,·)‖ ≤ ‖P - P'‖` (BVY `lem:data-processing`, line 464). -/
theorem l51_tv_sumFst_le (P P' : F × G → ℝ) :
    tvDist (fun g => ∑ f, P (f, g)) (fun g => ∑ f, P' (f, g)) ≤ tvDist P P' := by
  simp only [tvDist, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun f g => |P (f, g) - P' (f, g)|)]
  gcongr with g
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

end Generic

variable {ι O Q T0 V : Type*} [Fintype ι] [Fintype O] [Fintype Q] [Fintype T0] [Fintype V]
  [DecidableEq ι] [DecidableEq O] [DecidableEq Q] [DecidableEq T0] [DecidableEq V]
  {S : SkewSetup ι O Q T0 V}

/-- `P_{R_{-i} | W}(r) = ∑_{o,q} P_{Ω_i Q_i R_{-i} | W}`. -/
noncomputable def l51LawR (S : SkewSetup ι O Q T0 V) (i : ι) (r : Rm ι O T0 V i) : ℝ :=
  ∑ o, ∑ q, S.lawOQR i ((o, q), r)

theorem l51_lawR_eq (i : ι) (r : Rm ι O T0 V i) :
    l51LawR S i r = ∑ o, S.hol.QTV (ins i o r) := by
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [lawOQR, HolSetup.QTVU, HolSetup.QTV]
  exact sum_marginal (fun u => S.hol.Q (ins i o r).1 u (ins i o r).2) i

variable (hW : 0 < S.pW)
include hW

theorem l51_sum_lawO (i : ι) : ∑ o, S.lawO i o = 1 := by
  simp only [lawO]
  rw [← sum_ins i, HolSetup.sum_QTV hW]

theorem l51_lawR_nonneg (i : ι) (r : Rm ι O T0 V i) : 0 ≤ l51LawR S i r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lawOQR_nonneg hW i _

theorem l51_sum_lawR (i : ι) : ∑ r, l51LawR S i r = 1 := by
  simp only [l51_lawR_eq]
  rw [Finset.sum_comm, ← l51_sum_lawO hW i]
  rfl

theorem l51_sum_νQ : ∑ q, S.νQ q = 1 := by
  simp only [νQ]; rw [Finset.sum_comm]; exact S.sum_ν

/-- `P_{Q_i|W} P_{R|Q_i,W} = P_{Q_i R|W}` (`= ∑_o P_{Ω_i Q_i R|W}`). -/
theorem l51_jointOf_lawQ_condRQ (i : ι) (q : Q) (r : Rm ι O T0 V i) :
    jointOf (S.lawQ i) (S.condRQ i) (q, r) = ∑ o, S.lawOQR i ((o, q), r) := by
  simp only [jointOf, condRQ]
  refine mul_div_of_le (Finset.sum_nonneg fun _ _ => lawOQR_nonneg hW i _) ?_
  exact Finset.sum_le_sum fun o _ => Finset.single_le_sum
    (f := fun r' => S.lawOQR i ((o, q), r')) (fun _ _ => lawOQR_nonneg hW i _) (Finset.mem_univ r)

/-- The classical chain (lines 1680–1703), from items 3, 4, 1 of `lem:classical_skew`. -/
theorem l51_tv_chain (i : ι) :
    tvDist (jointOf S.νQ fun _ => l51LawR S i) (jointOf (S.lawQ i) (S.condRQ i)) ≤
      tvDist (jointOf (S.lawO i) fun _ => S.condRQ i S.qbot) (jointOf (S.lawO i) (S.condRO i)) +
      tvDist (jointOf S.νQ fun _ => S.condRQ i S.qbot) (jointOf S.νQ (S.condRQ i)) +
      tvDist (S.lawOQ i) S.νOQ := by
  have h1 : tvDist (jointOf S.νQ fun _ => l51LawR S i) (jointOf S.νQ fun _ => S.condRQ i S.qbot)
      ≤ tvDist (jointOf (S.lawO i) fun _ => S.condRQ i S.qbot)
          (jointOf (S.lawO i) (S.condRO i)) := by
    rw [tvDist_jointOf_right S.νQ _ _ (fun q => Finset.sum_nonneg fun o _ => S.ν_nonneg o q)]
    simp only [← Finset.sum_mul, l51_sum_νQ hW, one_mul]
    rw [tvDist_comm]
    have e1 : S.condRQ i S.qbot =
        fun r : Rm ι O T0 V i =>
          ∑ o : O, jointOf (S.lawO i) (fun _ => S.condRQ i S.qbot) (o, r) := by
      funext r; simp only [jointOf, ← Finset.sum_mul, l51_sum_lawO hW i, one_mul]
    have e2 : l51LawR S i = fun r => ∑ o : O, jointOf (S.lawO i) (S.condRO i) (o, r) := by
      funext r
      simp only [jointOf, lawO_mul_condRO hW, l51_lawR_eq]
    conv_lhs => rw [e1, e2]
    exact l51_tv_sumFst_le (jointOf (S.lawO i) fun _ => S.condRQ i S.qbot)
      (jointOf (S.lawO i) (S.condRO i))
  have h3 : tvDist (jointOf S.νQ (S.condRQ i)) (jointOf (S.lawQ i) (S.condRQ i)) ≤
      tvDist (S.lawOQ i) S.νOQ := by
    refine (tvDist_jointOf_left_le _ _ _ (fun q r => condRQ_nonneg hW i q r)
      (fun q => sum_condRQ_le hW i q)).trans ?_
    rw [tvDist_comm]
    change tvDist (fun q => ∑ o, S.lawOQ i (o, q)) (fun q => ∑ o, S.νOQ (o, q)) ≤ _
    exact l51_tv_sumFst_le (S.lawOQ i) S.νOQ
  linarith [tvDist_triangle (jointOf S.νQ fun _ => l51LawR S i)
      (jointOf S.νQ fun _ => S.condRQ i S.qbot) (jointOf (S.lawQ i) (S.condRQ i)),
    tvDist_triangle (jointOf S.νQ fun _ => S.condRQ i S.qbot) (jointOf S.νQ (S.condRQ i))
      (jointOf (S.lawQ i) (S.condRQ i))]

/-- The chain's left side is at most `1`. -/
theorem l51_tv_chain_le_one (i : ι) :
    tvDist (jointOf S.νQ fun _ => l51LawR S i) (jointOf (S.lawQ i) (S.condRQ i)) ≤ 1 := by
  refine tvDist_le_one (fun p => mul_nonneg (Finset.sum_nonneg fun o _ => S.ν_nonneg o _)
    (l51_lawR_nonneg hW i _)) (fun p => mul_nonneg (lawQ_nonneg hW i _) (condRQ_nonneg hW i _ _))
    ?_ ?_
  · simp only [jointOf, Fintype.sum_prod_type, ← Finset.mul_sum, l51_sum_lawR hW i, mul_one,
      l51_sum_νQ hW, le_refl]
  · rw [Fintype.sum_prod_type]
    simp only [fun q r => l51_jointOf_lawQ_condRQ hW i q r]
    rw [Finset.sum_comm]
    rw [← l51_sum_lawR hW i]
    exact (Finset.sum_congr rfl fun r _ => Finset.sum_comm).le

end L51

end BVY4

end MIPStar
