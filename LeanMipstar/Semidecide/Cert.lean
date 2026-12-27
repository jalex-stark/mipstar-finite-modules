import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Game.Basic

/-!
# Certified lower bounds on the entangled value

Given matrices `P^x_a`, `Q^y_b` (positive semidefinite), a nonzero vector `v`, and scales
`T_A, T_B > 0` with `T_A · 1 - ∑_a P^x_a ≥ 0` and `T_B · 1 - ∑_b Q^y_b ≥ 0`, the quantity
`∑_{x,y} w(x,y) ∑_{(a,b) winning} Re ⟨v, (P^x_a ⊗ Q^y_b) v⟩ / (T_A T_B ⟨v, v⟩ · total)`
is at most the entangled value. We also prove that a Hermitian, weakly diagonally dominant matrix
is positive semidefinite, which is the certificate used for `T · 1 - ∑ P ≥ 0`.
-/

open scoped Kronecker ComplexOrder
set_option linter.deprecated false
open Matrix

namespace MIPStar
namespace Semidecide

section PairVal

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]

/-- `Re ⟨v, (P ⊗ Q) v⟩`. -/
noncomputable def pairVal (P : Matrix ιA ιA ℂ) (Q : Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) : ℝ :=
  (star v ⬝ᵥ ((P ⊗ₖ Q) *ᵥ v)).re

lemma pairVal_nonneg {P : Matrix ιA ιA ℂ} {Q : Matrix ιB ιB ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (v : ιA × ιB → ℂ) : 0 ≤ pairVal P Q v := by
  obtain ⟨K, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hP
  obtain ⟨L, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hQ
  have e : (Kᴴ * K) ⊗ₖ (Lᴴ * L) = (K ⊗ₖ L)ᴴ * (K ⊗ₖ L) := by
    rw [conjTranspose_kronecker, mul_kronecker_mul]
  have h := (posSemidef_conjTranspose_mul_self (K ⊗ₖ L)).dotProduct_mulVec_nonneg v
  unfold pairVal
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

lemma pairVal_add_left (P P' : Matrix ιA ιA ℂ) (Q : Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) :
    pairVal (P + P') Q v = pairVal P Q v + pairVal P' Q v := by
  simp only [pairVal, add_kronecker, add_mulVec, dotProduct_add, Complex.add_re]

lemma pairVal_add_right (P : Matrix ιA ιA ℂ) (Q Q' : Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) :
    pairVal P (Q + Q') v = pairVal P Q v + pairVal P Q' v := by
  simp only [pairVal, kronecker_add, add_mulVec, dotProduct_add, Complex.add_re]

lemma pairVal_smul_left (r : ℝ) (P : Matrix ιA ιA ℂ) (Q : Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) :
    pairVal ((r : ℂ) • P) Q v = r * pairVal P Q v := by
  simp only [pairVal, smul_kronecker, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

lemma pairVal_smul_right (r : ℝ) (P : Matrix ιA ιA ℂ) (Q : Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) :
    pairVal P ((r : ℂ) • Q) v = r * pairVal P Q v := by
  simp only [pairVal, kronecker_smul, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

lemma pairVal_smul_vec (r : ℝ) (P : Matrix ιA ιA ℂ) (Q : Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) :
    pairVal P Q ((r : ℂ) • v) = r ^ 2 * pairVal P Q v := by
  simp only [pairVal, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

/-- Enlarging both factors by positive semidefinite matrices can only increase `pairVal`. -/
lemma pairVal_le_add {P R : Matrix ιA ιA ℂ} {Q R' : Matrix ιB ιB ℂ} (hP : P.PosSemidef)
    (hR : R.PosSemidef) (hQ : Q.PosSemidef) (hR' : R'.PosSemidef) (v : ιA × ιB → ℂ) :
    pairVal P Q v ≤ pairVal (P + R) (Q + R') v := by
  rw [pairVal_add_left, pairVal_add_right, pairVal_add_right]
  have := pairVal_nonneg hP hR' v
  have := pairVal_nonneg hR hQ v
  have := pairVal_nonneg hR hR' v
  linarith

end PairVal

lemma star_dotProduct_self_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
  have h := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v))
  apply Complex.ext
  · simp
  · simp [← h.2]

/-- A Hermitian matrix whose diagonal dominates the off-diagonal row sums is positive
semidefinite. -/
theorem posSemidef_of_diagDom {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (hM : M.IsHermitian)
    (h : ∀ i, ∑ j, (if i = j then 0 else ‖M i j‖) ≤ (M i i).re) : M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
  have him : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := hM.im_star_dotProduct_mulVec_self x
  refine Complex.nonneg_iff.mpr ⟨?_, him.symm⟩
  -- lower bound for each term
  set g : n → n → ℝ := fun i j =>
    if i = j then (M i i).re * ‖x i‖ ^ 2 else -(‖M i j‖ * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)
  have hterm : ∀ i j, g i j ≤ (star (x i) * (M i j * x j)).re := by
    intro i j
    simp only [g]
    split_ifs with hij
    · subst hij
      have : star (x i) * (M i i * x i) = M i i * ((Complex.normSq (x i) : ℝ) : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self]; simp only [Complex.star_def]; ring
      rw [this, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
    · have h1 : -‖star (x i) * (M i j * x j)‖ ≤ (star (x i) * (M i j * x j)).re := by
        have := Complex.abs_re_le_norm (star (x i) * (M i j * x j))
        have := neg_abs_le (star (x i) * (M i j * x j)).re
        linarith
      have h2 : ‖star (x i) * (M i j * x j)‖ = ‖M i j‖ * (‖x i‖ * ‖x j‖) := by
        rw [norm_mul, norm_mul, norm_star]; ring
      have h3 : 0 ≤ ‖M i j‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖x i‖ - ‖x j‖), mul_nonneg h3 (sq_nonneg (‖x i‖ - ‖x j‖))]
  have hsum : ∑ i, ∑ j, g i j ≤ (star x ⬝ᵥ (M *ᵥ x)).re := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  refine le_trans ?_ hsum
  set hh : n → n → ℝ := fun i j => if i = j then 0 else ‖M i j‖ * ‖x i‖ ^ 2
  have hsymm : ∀ i j, ‖M j i‖ = ‖M i j‖ := by
    intro i j
    rw [← hM.apply i j, norm_star]
  have hg : ∀ i j, g i j = (if i = j then (M i i).re * ‖x i‖ ^ 2 else 0) - hh i j / 2
      - hh j i / 2 := by
    intro i j
    simp only [g, hh]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [hsymm]; ring
  have hcomm : ∑ i, ∑ j, hh j i = ∑ i, ∑ j, hh i j := Finset.sum_comm
  set a : n → n → ℝ := fun i j => if i = j then (M i i).re * ‖x i‖ ^ 2 else 0
  have : ∑ i, ∑ j, g i j = ∑ i, ‖x i‖ ^ 2 * ((M i i).re - ∑ j, (if i = j then 0 else ‖M i j‖)) :=
    calc ∑ i, ∑ j, g i j
        = ∑ i, ∑ j, a i j - (∑ i, ∑ j, hh i j) / 2 - (∑ i, ∑ j, hh j i) / 2 := by
          simp only [hg, Finset.sum_sub_distrib, Finset.sum_div, a]
      _ = ∑ i, ∑ j, a i j - ∑ i, ∑ j, hh i j := by rw [hcomm]; ring
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_sub, Finset.mul_sum]
          congr 1
          · simp only [a, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hh]
            split_ifs <;> ring
  rw [this]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h i))

section Sound

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The numerator of the certified value:
`∑_{x,y} w(x,y) ∑_{(a,b) winning} Re ⟨v, (P^x_a ⊗ Q^y_b) v⟩`. -/
noncomputable def certNum (G : Game X Y A B) (P : X → A → Matrix ιA ιA ℂ)
    (Q : Y → B → Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) : ℝ :=
  ∑ x, ∑ y, G.w x y * ∑ a, ∑ b, if G.V x y a b then pairVal (P x a) (Q y b) v else 0

/-- Completing a sub-normalised family `P a / T` to a POVM by adding the slack to outcome `a0`. -/
noncomputable def completePOVM [DecidableEq A] (P : A → Matrix ιA ιA ℂ) (T : ℝ) (a0 : A)
    (a : A) : Matrix ιA ιA ℂ :=
  ((T⁻¹ : ℝ) : ℂ) • P a + if a = a0 then ((T⁻¹ : ℝ) : ℂ) • ((T : ℂ) • 1 - ∑ a', P a') else 0

omit [Fintype ιA] in
lemma completePOVM_psd [DecidableEq A] {P : A → Matrix ιA ιA ℂ} {T : ℝ} (a0 : A) (hT : 0 < T)
    (hP : ∀ a, (P a).PosSemidef) (hS : ((T : ℂ) • 1 - ∑ a, P a).PosSemidef) (a : A) :
    (completePOVM P T a0 a).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((T⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hT.le)
  refine ((hP a).smul hc).add ?_
  split_ifs
  · exact hS.smul hc
  · exact PosSemidef.zero

omit [Fintype ιA] in
lemma completePOVM_sum [DecidableEq A] (P : A → Matrix ιA ιA ℂ) {T : ℝ} (a0 : A) (hT : 0 < T) :
    ∑ a, completePOVM P T a0 a = 1 := by
  simp only [completePOVM, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Finset.smul_sum, smul_sub, smul_smul]
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hT.ne', Complex.ofReal_one, one_smul]
  abel

/-- Complete the certificate in its original dimensions, as needed for the
entanglement bound of `\label{thm:compression}`. -/
theorem certNum_div_le_winProb (a0 : A) (b0 : B)
    (G : Game X Y A B) (P : X → A → Matrix ιA ιA ℂ)
    (Q : Y → B → Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) (TA TB : ℝ) (hTA : 0 < TA) (hTB : 0 < TB)
    (hP : ∀ x a, (P x a).PosSemidef) (hQ : ∀ y b, (Q y b).PosSemidef)
    (hSA : ∀ x, ((TA : ℂ) • 1 - ∑ a, P x a).PosSemidef)
    (hSB : ∀ y, ((TB : ℂ) • 1 - ∑ b, Q y b).PosSemidef) (hv : 0 < (star v ⬝ᵥ v).re) :
    ∃ S : QStrategy X Y A B ιA ιB,
      certNum G P Q v / (TA * TB * (star v ⬝ᵥ v).re * G.total) ≤ G.winProb S.corr := by
  classical
  set q := (star v ⬝ᵥ v).re with hq
  set c : ℝ := (Real.sqrt q)⁻¹ with hc
  have hc2 : c ^ 2 = q⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hv.le]
  let S : QStrategy X Y A B ιA ιB :=
    { ψ := (c : ℂ) • v
      norm_ψ := by
        rw [star_smul, smul_dotProduct, dotProduct_smul, star_dotProduct_self_eq v, ← hq]
        simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul]
        rw [← sq, hc2, inv_mul_cancel₀ hv.ne', Complex.ofReal_one]
      alice := fun x => ⟨completePOVM (P x) TA a0, completePOVM_psd a0 hTA (hP x) (hSA x),
        completePOVM_sum (P x) a0 hTA⟩
      bob := fun y => ⟨completePOVM (Q y) TB b0, completePOVM_psd b0 hTB (hQ y) (hSB y),
        completePOVM_sum (Q y) b0 hTB⟩ }
  refine ⟨S, ?_⟩
  have key : ∀ x y a b, pairVal (P x a) (Q y b) v / (TA * TB * q) ≤ S.corr x y a b := by
    intro x y a b
    change _ ≤ pairVal (completePOVM (P x) TA a0 a) (completePOVM (Q y) TB b0 b) ((c : ℂ) • v)
    rw [pairVal_smul_vec, hc2]
    have hcA : (0 : ℂ) ≤ ((TA⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hTA.le)
    have hcB : (0 : ℂ) ≤ ((TB⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hTB.le)
    have hRA : (if a = a0 then ((TA⁻¹ : ℝ) : ℂ) • ((TA : ℂ) • 1 - ∑ a', P x a') else 0
        : Matrix ιA ιA ℂ).PosSemidef := by
      split_ifs
      · exact (hSA x).smul hcA
      · exact PosSemidef.zero
    have hRB : (if b = b0 then ((TB⁻¹ : ℝ) : ℂ) • ((TB : ℂ) • 1 - ∑ b', Q y b') else 0
        : Matrix ιB ιB ℂ).PosSemidef := by
      split_ifs
      · exact (hSB y).smul hcB
      · exact PosSemidef.zero
    have h := pairVal_le_add ((hP x a).smul hcA) hRA ((hQ y b).smul hcB) hRB v
    rw [pairVal_smul_left, pairVal_smul_right] at h
    unfold completePOVM
    have hq0 : 0 ≤ q⁻¹ := inv_nonneg.mpr hv.le
    calc pairVal (P x a) (Q y b) v / (TA * TB * q)
        = q⁻¹ * (TA⁻¹ * (TB⁻¹ * pairVal (P x a) (Q y b) v)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hq0
  unfold Game.winProb certNum
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hμ : G.w x y * (∑ a, ∑ b, if G.V x y a b then pairVal (P x a) (Q y b) v else 0) /
      (TA * TB * q * G.total) = G.μ x y * ∑ a, ∑ b,
        (if G.V x y a b then pairVal (P x a) (Q y b) v / (TA * TB * q) else 0) := by
    simp only [Game.μ, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · ring
    · ring
  rw [hμ]
  refine mul_le_mul_of_nonneg_left ?_ (G.μ_nonneg x y)
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  split_ifs
  · exact key x y a b
  · exact le_rfl

/-- **Soundness of certificates.** -/
theorem certNum_div_le_qValue (G : Game X Y A B) (P : X → A → Matrix ιA ιA ℂ)
    (Q : Y → B → Matrix ιB ιB ℂ) (v : ιA × ιB → ℂ) (TA TB : ℝ) (hTA : 0 < TA) (hTB : 0 < TB)
    (hP : ∀ x a, (P x a).PosSemidef) (hQ : ∀ y b, (Q y b).PosSemidef)
    (hSA : ∀ x, ((TA : ℂ) • 1 - ∑ a, P x a).PosSemidef)
    (hSB : ∀ y, ((TB : ℂ) • 1 - ∑ b, Q y b).PosSemidef) (hv : 0 < (star v ⬝ᵥ v).re) :
    certNum G P Q v / (TA * TB * (star v ⬝ᵥ v).re * G.total) ≤ G.qValue := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a0⟩⟩
  · simp [certNum, G.qValue_nonneg]
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b0⟩⟩
  · simp [certNum, G.qValue_nonneg]
  obtain ⟨S, h⟩ := certNum_div_le_winProb a0 b0 G P Q v TA TB hTA hTB hP hQ hSA hSB hv
  exact h.trans (G.le_qValue S)

end Sound

end Semidecide
end MIPStar
