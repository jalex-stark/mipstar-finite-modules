import Support.SosPolynomial
import Support.TailAsymptotic
import Support.QuotCanonical

/-! For every sufficiently large rank, two polynomial-size witnesses
supply all spectral and numerical hypotheses in the ambient and
parabolic portions of the binary verifier. -/
noncomputable section
namespace RootSOS
open Sec7 Sec7.Certificate Improve.Bit Improve.Bit.Canonical
open Polynomial Filter Topology

def upperPoly (B : ℝ[X]) : ℝ[X] :=
  let p := (B+1)^2 * B
  C 16 * ((C 8*p*p*B + 1)^2*p+1)

theorem rank_ready (B : ℝ[X]) :
    ∀ᶠ m : ℕ in atTop, 72 * (16777216*(upper (B.eval (m:ℝ)))^4)^2 ≤ RankTail.N m := by
  let P : ℝ[X] := C 72 * (C 16777216 * (upperPoly B)^4)^2
  have bound := (Sec4.Rank.polynomial_limit P).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [bound] with m h
  rw [div_lt_iff₀ (by positivity),one_mul] at h
  simpa only [P,upperPoly,upper,eval_mul,eval_C,eval_pow,eval_add,eval_one,RankTail.N,
    Sec4.Characters.size] using h.le

variable {Y Λ : Type} {m : ℕ} [Fintype Y]
    (a : Index m) (rel : Λ → List (Letter m Y ⊕ Letter m Y))

abbrev Ambient := Witness (Prepared.presentation rel) (Decompose.signed (Letter m Y))

abbrev Stabilizing := Witness (Prepared.presentation rel) (Stabilizer.subgen (test Y a))

theorem both [Nonempty (Letter m Y)] [Nonempty (Base Y a.base)]
    (w : Ambient rel) (v : Stabilizing a rel) {B : ℝ}
    (hw : w.Sized B) (hv : v.Sized B)
    (size : 72 * (16777216*(upper B)^4)^2 ≤ RankTail.N m) :
    ∃ (μ ν t : ℝ) (J Z : Type) (_ : Fintype J) (_ : Fintype Z)
      (z : J → GA (GroupOf rel)) (u : Z → GA (GroupOf rel)),
      SOS (Prepared.presentation rel) (lazyD (Stabilizer.subgen (test Y a))) ν z ∧
      SOS (Prepared.presentation rel) (lazyD (Decompose.signed (Letter m Y))) μ u ∧
      0 < μ ∧ μ ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 ∧ 1 ≤ t * μ ∧ 1 ≤ t * ν ∧
      72 * (16777216*t^4)^2 ≤ RankTail.N m := by
  obtain ⟨μ,Z,fz,u,am,pm,lm,tm⟩ :=
    w.endpoint (Equiv.sumComm _ _) Decompose.flip (w.polynomial hw)
  obtain ⟨ν,J,fj,z,st,pn,ln,tn⟩ :=
    v.endpoint (Equiv.sumComm _ _) (Stabilizer.subgen_flip _) (v.polynomial hv)
  exact ⟨μ,ν,upper B,J,Z,fj,fz,z,u,st,am,pm,lm,pn,ln,tm,tn,size⟩

end RootSOS
