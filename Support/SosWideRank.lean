import Support.SosWideTime

/-! A polynomial bound for both certificates independent of field
size. The original rank_ready theorem applies unchanged. -/
noncomputable section
namespace RootSOS
open Sec7 Sec7.Certificate Improve.Bit Improve.Bit.Canonical
namespace Witness
variable {I S : Type} [Fintype I] {R : Set (FreeGroup S)} {u : I → FreeGroup S}
    (w : Witness R u)

structure Wide (B : ℝ) : Prop where
  src : 4 * (Fintype.card w.A : ℝ) ≤ B
  dst : (Fintype.card I : ℝ) ≤ B
  left : (w.L : ℝ) ≤ B
  right : (w.M : ℝ) ≤ B
  large : 4*(Fintype.card w.A)^2 ≤ Fintype.card w.K

theorem wide_polynomial {B : ℝ} (h : w.Wide B) : w.wideTime ≤ upper B := by
  have b : 0 ≤ B := (Nat.cast_nonneg _).trans h.left
  let p := (B+1)^2 * B
  have pp : 0 ≤ p := by unfold p; positivity
  have le (J : Type) [Fintype J] (N : ℕ) (c : (Fintype.card J : ℝ) ≤ B) (s : (N : ℝ) ≤ B) :
      penalty J N ≤ p := by
    unfold penalty p
    gcongr
  have a : 4 * penalty w.A w.L ≤ p := by
    rw [penalty,mul_left_comm]
    have l := h.left
    have g := h.src
    unfold p
    gcongr
  have d := le _ _ h.dst h.right
  have f := (wide_separated w.A w.K w.size h.large).trans h.src
  have f' : (gap w.A w.K)⁻¹ ≤ 4*B := by linarith only [f,b]
  have nn := penalty_nn w.A w.L
  have nm := penalty_nn I w.M
  have pg := gap_pos w.size
  have ns : (w.wideSteps:ℝ) ≤ 8*p*p*B + 1 := by
    unfold wideSteps
    refine le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_
    rw [div_eq_mul_inv,show 8*p*p*B=2*p*p*(4*B) by ring]
    gcongr
  rw [wideTime,upper,← sq]
  gcongr

end Witness

variable {Y Λ : Type} {m : ℕ} [Fintype Y]
    (a : Index m) (rel : Λ → List (Letter m Y ⊕ Letter m Y))

theorem wide_both [Nonempty (Letter m Y)] [Nonempty (Base Y a.base)]
    (w : Ambient rel) (v : Stabilizing a rel) {B : ℝ}
    (hw : w.Wide B) (hv : v.Wide B)
    (size : 72 * (16777216*(upper B)^4)^2 ≤ RankTail.N m) :
    ∃ (μ ν t : ℝ) (J Z : Type) (_ : Fintype J) (_ : Fintype Z)
      (z : J → GA (GroupOf rel)) (u : Z → GA (GroupOf rel)),
      SOS (Prepared.presentation rel) (lazyD (Stabilizer.subgen (test Y a))) ν z ∧
      SOS (Prepared.presentation rel) (lazyD (Decompose.signed (Letter m Y))) μ u ∧
      0 < μ ∧ μ ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 ∧ 1 ≤ t * μ ∧ 1 ≤ t * ν ∧
      72 * (16777216*t^4)^2 ≤ RankTail.N m := by
  obtain ⟨μ,Z,fz,u,am,pm,lm,tm⟩ :=
    w.wide_endpoint (Equiv.sumComm _ _) Decompose.flip (w.wide_polynomial hw)
  obtain ⟨ν,J,fj,z,st,pn,ln,tn⟩ :=
    v.wide_endpoint (Equiv.sumComm _ _) (Stabilizer.subgen_flip _) (v.wide_polynomial hv)
  exact ⟨μ,ν,upper B,J,Z,fj,fz,z,u,st,am,pm,lm,pn,ln,tm,tn,size⟩

end RootSOS
