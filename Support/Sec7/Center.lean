import Support.Sec7.Orbit

/-! From approximation inside a finite subalgebra to the exact
'Sec7.CenterBound' used by transfer. The atoms are specified by the
diagonal action of the Hermitian center on their ranges. -/
noncomputable section
open Finset
namespace Sec7.Geometry

variable {n α S : Type*} [Fintype n] [DecidableEq n] [Fintype α] [Fintype S]
local notation "M" => Matrix n n ℂ
local notation "Q" => Tr.Q (matrixTrace n)
local notation "T" => Tr.τ (matrixTrace n)

def herm (x : M) := mid x (star x)
lemma Q_herm (x : M) : Q (herm x) = Q x - Q (star x - x) / 4 := by
  rw [herm, mid_eq, Tr.Q_star, (matrixTrace n).Q_sub_swap x (star x)]
  ring

lemma Q_herm_diff (x y : M) : Q (herm x - herm y) ≤ Q (x-y) := by
  have he : herm x - herm y = herm (x-y) := by
    simp only [herm, mid, star_sub]; module
  rw [he, Q_herm]
  exact sub_le_self _ (div_nonneg ((matrixTrace n).nn _) (by norm_num))

omit [Fintype n] [DecidableEq n] in
lemma herm_self (x : M) : star (herm x) = herm x := by
  rw [herm, mid, star_smul, star_trivial, star_add, star_star, add_comm]

lemma atom_herm (e x : M) (he : Proj e) : T (e * herm x) = T (e * x) := by
  have h : T (e * star x) = T (e*x) := by
    rw [← matrixTrace_star n (e*star x), star_mul, star_star, he.symm, (matrixTrace n).cycle]
  rw [herm, mid, mul_smul_comm, trace_smul, mul_add, map_add, h]
  ring

lemma atom_square (e x : M) (he : Proj e) (hp : 0 < T e) (r : ℝ) :
    Q (e*x) - (T (e*x))^2 / T e ≤ Q (e*x - r • e) := by
  have hd : dot (e*x) e = T (e*x) := by
    rw [dot_symm, dot, he.symm, ← mul_assoc, he.sq]
  have hd' : Q e = T e := by rw [Tr.Q, he.symm, he.sq]
  rw [sub_sq, Q_smul, hd', dot_smul, hd]
  have h : 2 * r * T (e*x) - r^2*T e ≤ (T (e*x))^2 / T e := by
    rw [le_div_iff₀ hp]
    nlinarith only [sq_nonneg (T (e*x) - r * T e)]
  linarith only [h]

variable (B : StarSubalgebra ℂ (Matrix n n ℂ)) (E : Resolution α (Matrix n n ℂ))

/-- A complete family of nonzero central projections on each of which
every central self-adjoint acts by a real scalar. -/
structure Atoms : Prop where
  pos : ∀ a, 0 < E.mass (matrixTrace n) a
  mem : ∀ a, E.p a ∈ B
  central : ∀ a, Fixed B (E.p a)
  scalar : ∀ z ∈ B, Fixed B z → star z = z → ∀ a, ∃ r : ℝ, E.p a * z = r • E.p a

lemma Fixed.herm_fixed {z : M} (hz : Fixed B z) : Fixed B (herm z) := by
  intro v hv
  have h : v * star z = star z * v := by
    have hu : units B (star v) := ⟨star_mem hv.1, un_star hv.2⟩
    simpa only [star_mul, star_star] using (congrArg star (hz _ hu)).symm
  simp only [herm, mid, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hz v hv, h]

lemma variance_le (he : Atoms B E) (x z : M) (hz : z ∈ B) (hc : Fixed B z) :
    E.realVariance (matrixTrace n) x ≤ Q (x-z) := by
  have hm : herm z ∈ B := by
    simpa only [herm, mid, Complex.coe_smul] using
      B.smul_mem (add_mem hz (star_mem hz)) (((1/2:ℝ)):ℂ)
  have hs := he.scalar _ hm (Fixed.herm_fixed B hc) (herm_self z)
  refine le_trans ?_ (Q_herm_diff x z)
  rw [Resolution.realVariance, ← Q_herm, ← E.split _ (herm x), ← sum_sub_distrib,
    ← E.split _ (herm x - herm z)]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨r,hr⟩ := hs a
  rw [mul_sub, hr, ← atom_herm (E.p a) x (E.proj a)]
  exact atom_square _ _ (E.proj a) (he.pos a) r

/-- The finite gap to the internal algebra, with no center or averaging
hypothesis. Only some approximant is required for each contraction. -/
def Approximation (g : S → M) (d C : ℝ) : Prop :=
  ∀ x, (∀ y, Q (x*y) ≤ Q y) →
    ∃ w ∈ B, Q (x-w) ≤ d + C * cost (matrixTrace n) g x

theorem center_bound [Nonempty n] (he : Atoms B E) (g : S → M) (d C : ℝ)
    (gap : Approximation B g d C) :
    CenterBound E (matrixTrace n) g (units B) d C := by
  intro x hx R h
  obtain ⟨w,hw,hq⟩ := gap x hx
  obtain ⟨z,hz,hf,hzq⟩ := central_approximation B x w hw R h
  exact (variance_le B E he x z hz hf).trans (hzq.trans (add_le_add hq le_rfl))

end Sec7.Geometry
