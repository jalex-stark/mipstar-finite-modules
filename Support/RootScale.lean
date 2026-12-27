import Support.RootFrob
import Support.SosRank

/-! Obtain the two binary-extension degrees at the same ambient rank.
Taking m = 12t + 9 makes each degree at least t, so a single polynomial
estimate against 2^t suffices for both field sizes. -/
noncomputable section
namespace RootScale
open Polynomial Filter Topology

def bound (n m : ℕ) : ℝ := ↑(100 * (n+1) * (m+1)^2 : ℕ)

theorem obtain_field (k : ℕ) (hk : 2 ≤ k) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2) (_ : Algebra (ZMod 2) K)
      (_ : Module.Basis (Fin k) (ZMod 2) K),
      Fintype.card K = 2^k ∧ Fintype.card (RootFrob.Aut K) = k := by
  let K := GaloisField 2 k
  letI : Fintype K := Fintype.ofFinite K
  have nz : k ≠ 0 := by omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 nz)
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,b,?_,RootFrob.card_eq b⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 k nz

lemma eventual_size (n : ℕ) :
    ∀ᶠ m in atTop, 72 * (16777216*(RootSOS.upper (bound n m))^4)^2 ≤ RankTail.N m := by
  let p : ℝ[X] := C (100*((n:ℝ)+1)) * (X+1)^2
  filter_upwards [RootSOS.rank_ready p] with m hm
  have e : bound n m = p.eval (m : ℝ) := by simp [p,bound]
  rwa [e]

lemma eventual_field (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, 4 * (5*(n+1)*(12*t+9))^2 ≤ 2^t := by
  let p : ℝ[X] := C 4 * (C (5*((n:ℝ)+1)) * (C 12*X + C 9))^2
  filter_upwards [(Sec4.Rank.polynomial_limit p).eventually (gt_mem_nhds zero_lt_one)] with t ht
  rw [div_lt_iff₀ (by positivity),one_mul] at ht
  simp only [p,eval_mul,eval_C,eval_pow,eval_add,eval_X] at ht
  exact_mod_cast ht.le

theorem obtain_rank (n : ℕ) :
    ∃ m k h : ℕ, 4 ≤ m ∧ 2 ≤ k ∧ 2 ≤ h ∧ m = 3*k ∧ m = 4*h+1 ∧
      4 * (5*(n+1)*m)^2 ≤ 2^k ∧ 4 * (5*(n+1)*m)^2 ≤ 2^h ∧
      72 * (16777216*(RootSOS.upper (bound n m))^4)^2 ≤ RankTail.N m := by
  obtain ⟨m₀,hm⟩ := eventually_atTop.mp (eventual_size n)
  obtain ⟨t,ht,ht₀⟩ := ((eventual_field n).and (eventually_ge_atTop m₀)).exists
  refine ⟨12*t+9,4*t+3,3*t+2,by omega,by omega,by omega,by omega,by omega,
    ht.trans ?_,ht.trans ?_,hm _ (by omega)⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

end RootScale
