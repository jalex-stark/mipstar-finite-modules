import FiniteModules.Squares

/-! Algebraic certificate for one spectral summand of a pair of averages.
The conclusion follows from a cubic identity, with no spectral theorem. -/
noncomputable section
namespace FiniteModules
open Polynomial
variable {G : Type} [Group G] {p q a t : GA G}

structure Proj (x : GA G) : Prop where
  symm : dag x = x
  idem : x*x = x

theorem Proj.compl (hp : Proj p) : Proj (1-p) := by
  refine ⟨by rw [map_sub,dag_one,hp.symm],?_⟩
  rw [sub_mul,one_mul,mul_sub,mul_one,hp.idem,sub_self,sub_zero]

theorem Proj.squares (hp : Proj p) : Squares p := by
  simpa only [hp.symm,hp.idem] using Squares.single p

theorem Proj.mul (hp : Proj p) (hq : Proj q) (h : p*q = q*p) : Proj (p*q) := by
  refine ⟨by rw [dag_mul,hp.symm,hq.symm,h],?_⟩
  rw [mul_assoc,← mul_assoc q,← h,mul_assoc p q,hq.idem,← mul_assoc,hp.idem]

lemma Proj.cut (ha : Proj a) (ht : dag t = t) (h : a*t = t*a) : Squares (a*t^2) := by
  have he : dag (a*t) * (a*t) = a*t^2 := by
    rw [dag_mul,ha.symm,ht,sq,← mul_assoc,← mul_assoc, mul_assoc t a a,ha.idem,← h,mul_assoc]
  rw [← he]
  exact Squares.single _

namespace Cubic
/-- Interpolation at -1,c,-c with the remainder displayed explicitly. -/
private lemma polynomial (c : ℝ) :
    (2*c*(1-c)^2*(1+c)) • ((1-X)*(1-X) - (1-c) • (1-X) : ℝ[X]) =
    (1+c)^2 • ((X+1)*(c • 1 - X))^2 + (4*c) • (X*X - (c*c) • 1)^2 +
    (X+1)*(X*X - (c*c) • 1) *
      (C ((1+c)^2 * (2*c-1) + 4*c) - C ((1+c)^2+4*c)*X) := by
  simp only [Polynomial.smul_eq_C_mul,map_mul,map_pow,map_sub,map_add,map_one,map_ofNat]
  ring

private lemma evaluate (c : ℝ) (x : GA G) :
    ∃ u : GA G, (2*c*(1-c)^2*(1+c)) • ((1-x)*(1-x) - (1-c) • (1-x)) =
      (1+c)^2 • ((x+1)*(c • 1 - x))^2 + (4*c) • (x*x - (c*c) • 1)^2 +
        (x+1)*(x*x - (c*c) • 1) * u := by
  have he := congrArg (aeval x) (polynomial c)
  simp only [map_smul,map_sub,map_mul,map_add,map_one,map_pow,aeval_X] at he
  exact ⟨_,he⟩

theorem positive {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (ha : Proj a) (ht : dag t = t) (hat : a*t = t*a)
    (kill : a*(t+1)*(t*t - (c*c) • 1) = 0) :
    Squares (a*((1-t)*(1-t) - (1-c) • (1-t))) := by
  let r := 2*c*(1-c)^2*(1+c)
  have hr : 0 < r := by unfold r; have := sub_pos.mpr hc'; positivity
  have h₁ : Squares (a * ((t+1)*(c • 1-t))^2) := by
    apply ha.cut
    · rw [dag_mul,map_sub,map_add,map_smul,dag_one,ht,mul_add,add_mul,mul_one,
        one_mul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    · have e : a*(c • 1-t) = (c • 1-t)*a := by
        rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,hat]
      rw [← mul_assoc,mul_add,hat,mul_one]
      rw [← show (t+1)*a = t*a+a by rw [add_mul,one_mul],mul_assoc,e,mul_assoc]
  have h₂ : Squares (a * (t*t - (c*c) • 1)^2) := by
    apply ha.cut
    · rw [map_sub,dag_mul,map_smul,ht,dag_one]
    · rw [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,← mul_assoc,hat,
        mul_assoc,hat,mul_assoc]
  have hp := (h₁.smul (sq_nonneg (1+c))).add (h₂.smul (show 0 ≤ 4*c by positivity))
  obtain ⟨u,hu⟩ := evaluate c t
  have he := congrArg (fun b => a*b) hu
  dsimp only at he
  rw [mul_add a,← mul_assoc a _ u,← mul_assoc a (t+1),kill,zero_mul,add_zero,mul_add a,
    mul_smul_comm,mul_smul_comm,mul_smul_comm] at he
  have hs : Squares (r • (a * ((1-t)*(1-t) - (1-c) • (1-t)))) := he.symm ▸ hp
  simpa only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using hs.smul (inv_pos.mpr hr).le

end Cubic
end FiniteModules
