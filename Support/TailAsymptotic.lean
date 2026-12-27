import Support.TailRank

/-! For all sufficiently large ranks the actual expansion and bit-smoothing
constants meet the two requirements of the finite correction argument. -/
noncomputable section
open Filter Topology Polynomial Sec7.Decompose
namespace RankTail

theorem eventually_ready (p : ℝ[X]) :
    ∀ᶠ m : ℕ in atTop, 5 ≤ m ∧
      ∀ (G : Type) [Fintype G] [Nonempty G] (k l : ℝ),
      0 < k → k ≤ 1 → 0 < l → l ≤ 1 →
      1 ≤ p.eval (m:ℝ) * k → 1 ≤ p.eval (m:ℝ) * l →
      ∃ b : ℝ, 0 < b ∧ 72 ≤ N m * b^2 ∧
        rate G (expansionRate G k) b ≤ 1/2 ∧
        6 * Stabilizer.cost l * rate G (expansionRate G k) b ≤ 1/2 := by
  let P : ℝ[X] := C 72 * (C 16777216 * p^4)^2
  have bound := (Sec4.Rank.polynomial_limit P).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 5,bound] with m hm h
  refine ⟨hm, ?_⟩
  intro G fg ng k l hk hk' hl hl' ht hu
  refine choose_scale G hk hk' hl hl' ht hu ?_
  rw [div_lt_iff₀ (by positivity),one_mul] at h
  simpa only [P,eval_mul,eval_C,eval_pow,N,Sec4.Characters.size] using h.le

end RankTail
