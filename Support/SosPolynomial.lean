import Support.SosTransfer

/-! The inverse spectral constant grows at most polynomially in the
two list sizes and the maximum lengths of the two changes of basis.
There is no additional numerical assumption on the margin. -/
noncomputable section
namespace RootSOS

lemma separated (A K : Type) [Fintype A] [Nonempty A] [Field K] [Fintype K]
    (size : (Fintype.card A - 1)^2 < Fintype.card K) :
    (gap A K)⁻¹ ≤ 4 * (Fintype.card (A × K) : ℝ) := by
  let n : ℝ := Fintype.card A
  let q : ℝ := Fintype.card K
  have hn : 0 < n := by unfold n; positivity
  have hq : 0 < q := by unfold q; positivity
  have ha : 1 ≤ Fintype.card A := Fintype.card_pos
  have sub : (n-1)^2 + 1 ≤ q := by
    have u : ((↑(Fintype.card A - 1) : ℝ))^2 + 1 ≤ q := by
      unfold q; exact_mod_cast Nat.succ_le_of_lt size
    simpa only [Nat.cast_sub ha,Nat.cast_one] using u
  have ineq : 1 ≤ 2*q - 2*(n-1)*Real.sqrt q := by
    linarith only [sq_nonneg (Real.sqrt q - (n-1)),Real.sq_sqrt hq.le,sub]
  rw [inv_le_iff_one_le_mul₀' (gap_pos size),Fintype.card_prod,Nat.cast_mul]
  change 1 ≤ (2*n)⁻¹ * (1-(n-1)*(Real.sqrt q)⁻¹) * (4*(n*q))
  have ep : 0 < Real.sqrt q := by positivity
  rw [show (2*n)⁻¹ * (1-(n-1)*(Real.sqrt q)⁻¹) * (4*(n*q)) =
      2*q - 2*(n-1)*Real.sqrt q by
        field_simp
        nlinarith only [congrArg (fun t => (n-1)*t) (Real.sq_sqrt hq.le)]]
  exact ineq

def upper (B : ℝ) :=
  let p := (B+1)^2 * B
  16 * ((8*p*p*B + 1)^2 * p + 1)

namespace Witness
variable {I S : Type} [Fintype I] {R : Set (FreeGroup S)} {u : I → FreeGroup S}
    (w : Witness R u)

structure Sized (B : ℝ) : Prop where
  src : (Fintype.card (w.A × w.K) : ℝ) ≤ B
  dst : (Fintype.card I : ℝ) ≤ B
  left : (w.L : ℝ) ≤ B
  right : (w.M : ℝ) ≤ B

theorem polynomial {B : ℝ} (h : w.Sized B) : w.time ≤ upper B := by
  have b : 0 ≤ B := (Nat.cast_nonneg _).trans h.left
  let p := (B+1)^2 * B
  have pp : 0 ≤ p := by unfold p; positivity
  have le (J : Type) [Fintype J] (N : ℕ) (c : (Fintype.card J : ℝ) ≤ B) (s : (N : ℝ) ≤ B) :
      penalty J N ≤ p := by
    unfold penalty p
    gcongr
  have a := le _ _ h.src h.left
  have d := le _ _ h.dst h.right
  have f := (separated w.A w.K w.size).trans
    (mul_le_mul_of_nonneg_left h.src (by norm_num : (0:ℝ) ≤ 4))
  have nn := penalty_nn (w.A × w.K) w.L
  have nm := penalty_nn I w.M
  have pg := gap_pos w.size
  have ns : (w.steps:ℝ) ≤ 8*p*p*B + 1 := by
    unfold steps
    refine le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_
    rw [div_eq_mul_inv,show 8*p*p*B=2*p*p*(4*B) by ring]
    gcongr
  rw [time,upper,← sq]
  gcongr

end Witness
end RootSOS
