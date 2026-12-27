import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/- Gao–Yu–Zhi, ThomGame/Analysis/NormalizedHilbertSchmidt.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# The dimension-normalized Hilbert--Schmidt norm of complex matrices

The normalization is by the full matrix dimension. The entrywise formula
and the normalized trace of A* A are proved equal to this norm, which is
defined from the established Frobenius norm.
-/

namespace MIPStar.Connes.AltPort

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate

abbrev CMatrix (d : Nat) := Matrix (Fin d) (Fin d) ℂ
abbrev UnitaryMatrix (d : Nat) := Matrix.unitaryGroup (Fin d) ℂ

noncomputable def normalizedTrace {d : Nat} (A : CMatrix d) : ℂ := A.trace / d

noncomputable def hsNorm {d : Nat} (A : CMatrix d) : ℝ := ‖A‖ / Real.sqrt d

variable {d : Nat}

theorem hsNorm_nonneg (A : CMatrix d) : 0 ≤ hsNorm A := by
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

@[simp] theorem hsNorm_zero : hsNorm (0 : CMatrix d) = 0 := by
  simp [hsNorm]

@[simp] theorem hsNorm_neg (A : CMatrix d) : hsNorm (-A) = hsNorm A := by
  simp [hsNorm]

theorem hsNorm_add_le (A B : CMatrix d) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  unfold hsNorm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem hsNorm_sub_comm (A B : CMatrix d) : hsNorm (A - B) = hsNorm (B - A) := by
  exact congrArg (fun x : ℝ => x / Real.sqrt d) (norm_sub_rev A B)

@[simp] theorem hsNorm_smul (c : ℂ) (A : CMatrix d) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  simp only [hsNorm, norm_smul, mul_div_assoc]

@[simp] theorem hsNorm_conjTranspose (A : CMatrix d) : hsNorm Aᴴ = hsNorm A := by
  simp only [hsNorm, Matrix.frobenius_norm_conjTranspose]

theorem frobenius_eq_sqrt_entries (A : CMatrix d) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem hsNorm_eq_sqrt_entries (A : CMatrix d) :
    hsNorm A = Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / d) := by
  rw [hsNorm, frobenius_eq_sqrt_entries, Real.sqrt_div
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]

theorem trace_gram (A : CMatrix d) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_comm

theorem trace_gram_re (A : CMatrix d) :
    (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [trace_gram, Complex.ofReal_re]

theorem normalizedTrace_re (A : CMatrix d) :
    (normalizedTrace A).re = A.trace.re / d := by
  change (A.trace / ((d : ℝ) : ℂ)).re = _
  rw [Complex.div_ofReal_re]

theorem hsNorm_eq_sqrt_trace (A : CMatrix d) :
    hsNorm A = Real.sqrt (normalizedTrace (Aᴴ * A)).re := by
  rw [normalizedTrace_re, trace_gram_re, hsNorm_eq_sqrt_entries]

variable [NeZero d]

theorem dimension_sqrt_pos : 0 < Real.sqrt (d : ℝ) := by
  exact Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))

@[simp] theorem hsNorm_eq_zero_iff (A : CMatrix d) : hsNorm A = 0 ↔ A = 0 := by
  rw [hsNorm, div_eq_zero_iff]
  simp only [ne_of_gt (dimension_sqrt_pos (d := d)), or_false, norm_eq_zero]

@[simp] theorem hsNorm_sub_eq_zero_iff (A B : CMatrix d) : hsNorm (A - B) = 0 ↔ A = B := by
  rw [hsNorm_eq_zero_iff, sub_eq_zero]

@[simp] theorem normalizedTrace_one : normalizedTrace (1 : CMatrix d) = 1 := by
  simp [normalizedTrace, Matrix.trace_one, NeZero.ne d]

@[simp] theorem hsNorm_one : hsNorm (1 : CMatrix d) = 1 := by
  rw [hsNorm_eq_sqrt_trace]
  simp

omit [NeZero d] in
theorem hsNorm_sq (A : CMatrix d) :
    hsNorm A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / d := by
  rw [hsNorm_eq_sqrt_entries, Real.sq_sqrt]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (Nat.cast_nonneg _)

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/UnitaryHilbertSchmidt.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Dimension-independent Hilbert--Schmidt estimates on actual unitaries

Left and right unitary multiplication preserve the normalized norm.
Distance to the identity is symmetric under inversion, invariant under
conjugation, subadditive on products and bounded by two in every positive
dimension. These estimates will control relation errors and their limits.
-/

namespace MIPStar.Connes.AltPort

open Matrix

variable {d : Nat}

theorem hsNorm_unitary_mul (U : UnitaryMatrix d) (A : CMatrix d) :
    hsNorm (U.val * A) = hsNorm A := by
  have hU : U.valᴴ * U.val = 1 := U.prop.1
  have he : (U.val * A)ᴴ * (U.val * A) = Aᴴ * A := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc U.valᴴ U.val A, hU, one_mul]
  rw [hsNorm_eq_sqrt_trace, he, ← hsNorm_eq_sqrt_trace]

theorem hsNorm_mul_unitary (A : CMatrix d) (U : UnitaryMatrix d) :
    hsNorm (A * U.val) = hsNorm A := by
  rw [← hsNorm_conjTranspose (A * U.val), conjTranspose_mul]
  change hsNorm ((U⁻¹).val * Aᴴ) = _
  rw [hsNorm_unitary_mul, hsNorm_conjTranspose]

noncomputable def unitaryDist (U V : UnitaryMatrix d) : ℝ := hsNorm (U.val - V.val)

noncomputable def unitaryLength (U : UnitaryMatrix d) : ℝ := unitaryDist U 1

theorem unitaryDist_nonneg (U V : UnitaryMatrix d) : 0 ≤ unitaryDist U V := hsNorm_nonneg _

theorem unitaryDist_comm (U V : UnitaryMatrix d) : unitaryDist U V = unitaryDist V U :=
  hsNorm_sub_comm _ _

@[simp] theorem unitaryDist_self (U : UnitaryMatrix d) : unitaryDist U U = 0 := by
  simp [unitaryDist]

theorem unitaryDist_triangle (U V W : UnitaryMatrix d) :
    unitaryDist U W ≤ unitaryDist U V + unitaryDist V W := by
  have h := hsNorm_add_le (U.val - V.val) (V.val - W.val)
  simpa only [unitaryDist, sub_add_sub_cancel] using h

theorem unitaryDist_mul_left (U V W : UnitaryMatrix d) :
    unitaryDist (U * V) (U * W) = unitaryDist V W := by
  change hsNorm (U.val * V.val - U.val * W.val) = _
  rw [← mul_sub, hsNorm_unitary_mul]
  rfl

theorem unitaryDist_mul_right (U V W : UnitaryMatrix d) :
    unitaryDist (U * W) (V * W) = unitaryDist U V := by
  change hsNorm (U.val * W.val - V.val * W.val) = _
  rw [← sub_mul, hsNorm_mul_unitary]
  rfl

theorem unitaryLength_nonneg (U : UnitaryMatrix d) : 0 ≤ unitaryLength U := unitaryDist_nonneg _ _

@[simp] theorem unitaryLength_one : unitaryLength (1 : UnitaryMatrix d) = 0 := unitaryDist_self _

@[simp] theorem unitaryLength_inv (U : UnitaryMatrix d) : unitaryLength U⁻¹ = unitaryLength U := by
  have h := unitaryDist_mul_left U U⁻¹ 1
  simpa only [unitaryLength, mul_inv_cancel, mul_one, unitaryDist_comm 1 U] using h.symm

theorem unitaryLength_mul_le (U V : UnitaryMatrix d) :
    unitaryLength (U * V) ≤ unitaryLength U + unitaryLength V := by
  have h := unitaryDist_triangle (U * V) (1 * V) 1
  rw [unitaryDist_mul_right, one_mul] at h
  exact h

@[simp] theorem unitaryLength_conj (U V : UnitaryMatrix d) :
    unitaryLength (U * V * U⁻¹) = unitaryLength V := by
  unfold unitaryLength
  rw [← mul_inv_cancel U, unitaryDist_mul_right, mul_inv_cancel]
  simpa only [mul_one] using unitaryDist_mul_left U V 1

theorem unitaryDist_eq_length (U V : UnitaryMatrix d) :
    unitaryDist U V = unitaryLength (U * V⁻¹) := by
  have h := unitaryDist_mul_right U V V⁻¹
  simpa only [unitaryLength, mul_inv_cancel] using h.symm

variable [NeZero d]

@[simp] theorem unitaryDist_eq_zero_iff (U V : UnitaryMatrix d) : unitaryDist U V = 0 ↔ U = V := by
  rw [unitaryDist, hsNorm_sub_eq_zero_iff]
  exact Subtype.val_inj

@[simp] theorem unitaryLength_eq_zero_iff (U : UnitaryMatrix d) : unitaryLength U = 0 ↔ U = 1 :=
  unitaryDist_eq_zero_iff _ _

@[simp] theorem hsNorm_unitary (U : UnitaryMatrix d) : hsNorm U.val = 1 := by
  have h := hsNorm_unitary_mul U 1
  simpa only [mul_one, hsNorm_one] using h

theorem unitaryDist_le_two (U V : UnitaryMatrix d) : unitaryDist U V ≤ 2 := by
  have h := hsNorm_add_le U.val (-V.val)
  simpa only [← sub_eq_add_neg, hsNorm_neg, hsNorm_unitary, unitaryDist, one_add_one_eq_two] using h

theorem unitaryLength_le_two (U : UnitaryMatrix d) : unitaryLength U ≤ 2 := unitaryDist_le_two _ _

theorem unitaryLength_neg_one : unitaryLength (-1 : UnitaryMatrix d) = 2 := by
  change hsNorm (-(1 : CMatrix d) - 1) = 2
  have h : -(1 : CMatrix d) - 1 = (-2 : ℂ) • (1 : CMatrix d) := by
    simp [neg_smul, two_smul, sub_eq_add_neg]
  rw [h, hsNorm_smul, hsNorm_one]
  norm_num

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixOperatorBounds.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Operator bounds for the normalized Hilbert--Schmidt norm

The operator norm is the actual norm on Euclidean-space endomorphisms.
Columnwise estimates prove the dimension-independent inequalities needed
for the two-sided ideal of 2-null bounded matrix sequences.
-/

namespace MIPStar.Connes.AltPort

open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable def matrixOpNorm {d : Nat} (A : CMatrix d) : ℝ := ‖A‖

variable {d : Nat}

theorem matrixOpNorm_nonneg (A : CMatrix d) : 0 ≤ matrixOpNorm A := norm_nonneg _

@[simp] theorem matrixOpNorm_zero : matrixOpNorm (0 : CMatrix d) = 0 := norm_zero

@[simp] theorem matrixOpNorm_neg (A : CMatrix d) : matrixOpNorm (-A) = matrixOpNorm A := norm_neg _

theorem matrixOpNorm_add_le (A B : CMatrix d) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B := norm_add_le _ _

theorem matrixOpNorm_mul_le (A B : CMatrix d) :
    matrixOpNorm (A * B) ≤ matrixOpNorm A * matrixOpNorm B := norm_mul_le _ _

@[simp] theorem matrixOpNorm_star (A : CMatrix d) : matrixOpNorm (star A) = matrixOpNorm A :=
  norm_star _

@[simp] theorem matrixOpNorm_smul (c : ℂ) (A : CMatrix d) :
    matrixOpNorm (c • A) = ‖c‖ * matrixOpNorm A := norm_smul _ _

theorem matrixOpNorm_one_le : matrixOpNorm (1 : CMatrix d) ≤ 1 := by
  rcases subsingleton_or_nontrivial (CMatrix d) with h | h
  · have he : (1 : CMatrix d) = 0 := Subsingleton.elim _ _
    rw [he, matrixOpNorm_zero]
    exact zero_le_one
  · exact le_of_eq (norm_one (α := CMatrix d))

theorem matrixOpNorm_unitary_le (U : UnitaryMatrix d) : matrixOpNorm U.val ≤ 1 := by
  have h := CStarRing.norm_coe_unitary_mul U (1 : CMatrix d)
  simpa only [matrixOpNorm, mul_one] using (le_of_eq h).trans matrixOpNorm_one_le

theorem column_square_bound (A B : CMatrix d) (j : Fin d) :
    (∑ i, ‖(A * B) i j‖ ^ 2) ≤ matrixOpNorm A ^ 2 * ∑ i, ‖B i j‖ ^ 2 := by
  let x : EuclideanSpace ℂ (Fin d) := toLp 2 (fun i => B i j)
  have h := A.l2_opNorm_mulVec x
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  have hv : (EuclideanSpace.equiv (Fin d) ℂ).symm (A *ᵥ x.ofLp) =
      (toLp 2 (fun i => (A * B) i j) : EuclideanSpace ℂ (Fin d)) := by
    ext i
    rfl
  rw [hv] at hsq
  have hs : ‖(toLp 2 (fun i => (A * B) i j) : EuclideanSpace ℂ (Fin d))‖ ^ 2 ≤
      matrixOpNorm A ^ 2 * ‖x‖ ^ 2 := by
    simpa only [mul_pow, matrixOpNorm] using hsq
  simpa only [EuclideanSpace.norm_sq_eq, x] using hs

theorem hsNorm_mul_le_left (A B : CMatrix d) :
    hsNorm (A * B) ≤ matrixOpNorm A * hsNorm B := by
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (matrixOpNorm_nonneg _) (hsNorm_nonneg _))).mp
  rw [mul_pow, hsNorm_sq, hsNorm_sq]
  calc
    (∑ i, ∑ j, ‖(A * B) i j‖ ^ 2) / d = (∑ j, ∑ i, ‖(A * B) i j‖ ^ 2) / d := by
      rw [Finset.sum_comm]
    _ ≤ (∑ j, matrixOpNorm A ^ 2 * ∑ i, ‖B i j‖ ^ 2) / d :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => column_square_bound A B j)
        (Nat.cast_nonneg _)
    _ = matrixOpNorm A ^ 2 * ((∑ i, ∑ j, ‖B i j‖ ^ 2) / d) := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc]

theorem hsNorm_mul_le_right (A B : CMatrix d) :
    hsNorm (A * B) ≤ hsNorm A * matrixOpNorm B := by
  have h := hsNorm_mul_le_left Bᴴ Aᴴ
  simpa only [← conjTranspose_mul, hsNorm_conjTranspose, matrixOpNorm,
    Matrix.l2_opNorm_conjTranspose, mul_comm] using h

theorem hsNorm_le_matrixOpNorm [NeZero d] (A : CMatrix d) : hsNorm A ≤ matrixOpNorm A := by
  simpa only [mul_one, hsNorm_one] using hsNorm_mul_le_left A 1

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/NormalizedTraceBounds.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Normalized matrix traces and their dimension-independent bound

Cauchy--Schwarz for the flattened matrix and identity gives the normalized
trace bound by the normalized Hilbert--Schmidt norm. The formulas here use
actual complex matrix traces, including the trace of the positive square.
-/

namespace MIPStar.Connes.AltPort

open Matrix WithLp
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

variable {d : Nat}

@[simp] theorem normalizedTrace_zero : normalizedTrace (0 : CMatrix d) = 0 := by
  simp [normalizedTrace]

@[simp] theorem normalizedTrace_add (A B : CMatrix d) :
    normalizedTrace (A + B) = normalizedTrace A + normalizedTrace B := by
  simp [normalizedTrace, add_div]

@[simp] theorem normalizedTrace_sub (A B : CMatrix d) :
    normalizedTrace (A - B) = normalizedTrace A - normalizedTrace B := by
  simp [normalizedTrace, sub_div]

@[simp] theorem normalizedTrace_smul (c : ℂ) (A : CMatrix d) :
    normalizedTrace (c • A) = c * normalizedTrace A := by
  simp [normalizedTrace, mul_div_assoc]

@[simp] theorem normalizedTrace_star (A : CMatrix d) :
    normalizedTrace (star A) = star (normalizedTrace A) := by
  simp [normalizedTrace, Matrix.star_eq_conjTranspose]

theorem normalizedTrace_mul_comm (A B : CMatrix d) :
    normalizedTrace (A * B) = normalizedTrace (B * A) := by
  rw [normalizedTrace, normalizedTrace, Matrix.trace_mul_comm]

theorem normalizedTrace_gram (A : CMatrix d) :
    normalizedTrace (star A * A) = ((hsNorm A ^ 2 : ℝ) : ℂ) := by
  rw [normalizedTrace, Matrix.star_eq_conjTranspose, trace_gram, hsNorm_sq]
  push_cast
  rfl

theorem norm_trace_le_sqrt_dim_mul_frobenius (A : CMatrix d) :
    ‖A.trace‖ ≤ Real.sqrt d * ‖A‖ := by
  classical
  let E : EuclideanSpace ℂ (Fin d × Fin d) := toLp 2 (fun ij => (1 : CMatrix d) ij.1 ij.2)
  let V : EuclideanSpace ℂ (Fin d × Fin d) := toLp 2 (fun ij => A ij.1 ij.2)
  have hi : inner ℂ E V = A.trace := by
    simp [E, V, EuclideanSpace.inner_toLp_toLp, dotProduct,
      Fintype.sum_prod_type, Matrix.one_apply, Matrix.trace, Matrix.diag]
  have hE : ‖E‖ = Real.sqrt d := by
    have hentry (i j : Fin d) : ‖(1 : CMatrix d) i j‖ ^ 2 = if i = j then 1 else 0 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp only [E, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp_rw [hentry]
    simp
  have hV : ‖V‖ = ‖A‖ := by
    simp only [V, EuclideanSpace.norm_eq, Fintype.sum_prod_type, frobenius_eq_sqrt_entries]
  simpa only [hi, hE, hV] using norm_inner_le_norm (𝕜 := ℂ) E V

theorem norm_normalizedTrace_le_hsNorm [NeZero d] (A : CMatrix d) :
    ‖normalizedTrace A‖ ≤ hsNorm A := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hs := dimension_sqrt_pos (d := d)
  calc
    ‖normalizedTrace A‖ = ‖A.trace‖ / d := by simp [normalizedTrace]
    _ ≤ (Real.sqrt d * ‖A‖) / d :=
      div_le_div_of_nonneg_right (norm_trace_le_sqrt_dim_mul_frobenius A) hd.le
    _ = hsNorm A := by
      unfold hsNorm
      apply (div_eq_div_iff (ne_of_gt hd) (ne_of_gt hs)).mpr
      calc
        Real.sqrt d * ‖A‖ * Real.sqrt d = ‖A‖ * Real.sqrt d ^ 2 := by ring
        _ = ‖A‖ * d := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]

theorem norm_normalizedTrace_le_matrixOpNorm [NeZero d] (A : CMatrix d) :
    ‖normalizedTrace A‖ ≤ matrixOpNorm A :=
  (norm_normalizedTrace_le_hsNorm A).trans (hsNorm_le_matrixOpNorm A)

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/FiniteMatrixHilbert.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# The normalized trace Hilbert space of a single matrix algebra

A separate type carries the normalized Hilbert--Schmidt norm. Its
linear equivalence with the actual matrix algebra fixes every entry.
-/

namespace MIPStar.Connes.AltPort

def FiniteMatrixHilbert (d : Nat) := CMatrix d

variable (d : Nat)

instance finiteMatrixHilbertAddCommGroup : AddCommGroup (FiniteMatrixHilbert d) :=
  inferInstanceAs (AddCommGroup (CMatrix d))

instance finiteMatrixHilbertModule : Module ℂ (FiniteMatrixHilbert d) :=
  inferInstanceAs (Module ℂ (CMatrix d))

def finiteMatrixHilbertEquiv : CMatrix d ≃ₗ[ℂ] FiniteMatrixHilbert d := LinearEquiv.refl ℂ _

instance finiteMatrixHilbertFiniteDimensional : FiniteDimensional ℂ (FiniteMatrixHilbert d) :=
  FiniteDimensional.of_injective (finiteMatrixHilbertEquiv d).symm.toLinearMap
    (finiteMatrixHilbertEquiv d).symm.injective

variable [NeZero d]

@[reducible] noncomputable def finiteMatrixHilbertInnerCore : InnerProductSpace.Core ℂ (FiniteMatrixHilbert d) where
  inner x y := normalizedTrace (star ((finiteMatrixHilbertEquiv d).symm x) * (finiteMatrixHilbertEquiv d).symm y)
  conj_inner_symm x y := by
    change star (normalizedTrace _) = normalizedTrace _
    rw [← normalizedTrace_star, star_mul, star_star]
  re_inner_nonneg x := by
    rw [normalizedTrace_gram, RCLike.re_to_complex, Complex.ofReal_re]
    exact sq_nonneg _
  add_left x y z := by
    rw [map_add, star_add, add_mul, normalizedTrace_add]
  smul_left x y c := by
    rw [map_smul, star_smul, smul_mul_assoc, normalizedTrace_smul]
    rfl
  definite x hx := by
    apply (finiteMatrixHilbertEquiv d).symm.injective
    have hz : hsNorm ((finiteMatrixHilbertEquiv d).symm x) ^ 2 = 0 := by
      rw [normalizedTrace_gram, Complex.ofReal_eq_zero] at hx
      exact hx
    exact (hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hz)

noncomputable instance finiteMatrixHilbertNormedAddCommGroup : NormedAddCommGroup (FiniteMatrixHilbert d) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := finiteMatrixHilbertInnerCore d)

noncomputable instance finiteMatrixHilbertInnerProductSpace : InnerProductSpace ℂ (FiniteMatrixHilbert d) :=
  letI := finiteMatrixHilbertInnerCore d
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (FiniteMatrixHilbert d))

theorem finiteMatrixHilbert_inner (A B : CMatrix d) :
    inner ℂ (finiteMatrixHilbertEquiv d A) (finiteMatrixHilbertEquiv d B) = normalizedTrace (star A * B) := rfl

theorem finiteMatrixHilbert_norm (A : CMatrix d) : ‖finiteMatrixHilbertEquiv d A‖ = hsNorm A := by
  change Real.sqrt (normalizedTrace (star A * A)).re = hsNorm A
  rw [normalizedTrace_gram, Complex.ofReal_re, Real.sqrt_sq (hsNorm_nonneg _)]

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixUnitaryConjugation.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Unitary conjugation in the matrix algebra and trace Hilbert space

Conjugation preserves both actual matrix norms and the normalized trace.
Its trace adjoint is conjugation by the inverse unitary. The difference
from the identity has the same trace norm as the actual commutator.
-/

namespace MIPStar.Connes.AltPort

open scoped Matrix.Norms.L2Operator

variable {d : Nat}

noncomputable def matrixUnitaryConjugation (U : UnitaryMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d :=
  (LinearMap.mulRight ℂ (star U.val)).comp (LinearMap.mulLeft ℂ U.val)

@[simp] theorem matrixUnitaryConjugation_apply (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixUnitaryConjugation U X = U.val * X * star U.val := rfl

@[simp] theorem matrixUnitaryConjugation_one (U : UnitaryMatrix d) :
    matrixUnitaryConjugation U 1 = 1 := by
  simpa only [matrixUnitaryConjugation_apply, mul_one] using U.prop.2

@[simp] theorem matrixUnitaryConjugation_star (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixUnitaryConjugation U (star X) = star (matrixUnitaryConjugation U X) := by
  simp only [matrixUnitaryConjugation_apply, star_mul, star_star, mul_assoc]

theorem matrixUnitaryConjugation_inv (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixUnitaryConjugation U⁻¹ (matrixUnitaryConjugation U X) = X := by
  simp only [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_star]
  calc
    _ = (star U.val * U.val) * X * (star U.val * U.val) := by simp only [mul_assoc]
    _ = X := by rw [U.prop.1, one_mul, mul_one]

@[simp] theorem matrixUnitaryConjugation_matrixOpNorm (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixOpNorm (matrixUnitaryConjugation U X) = matrixOpNorm X := by
  change ‖U.val * X * (U⁻¹).val‖ = ‖X‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

@[simp] theorem matrixUnitaryConjugation_hsNorm (U : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (matrixUnitaryConjugation U X) = hsNorm X := by
  change hsNorm (U.val * X * (U⁻¹).val) = hsNorm X
  rw [hsNorm_mul_unitary, hsNorm_unitary_mul]

@[simp] theorem matrixUnitaryConjugation_trace (U : UnitaryMatrix d) (X : CMatrix d) :
    normalizedTrace (matrixUnitaryConjugation U X) = normalizedTrace X := by
  rw [matrixUnitaryConjugation_apply, normalizedTrace_mul_comm, ← mul_assoc, U.prop.1, one_mul]

theorem matrixUnitaryConjugation_pairing (U : UnitaryMatrix d) (X Y : CMatrix d) :
    normalizedTrace (star (matrixUnitaryConjugation U X) * Y) =
      normalizedTrace (star X * matrixUnitaryConjugation U⁻¹ Y) := by
  simp only [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_mul, star_star]
  change normalizedTrace ((U.val * (star X * star U.val)) * Y) =
    normalizedTrace (star X * (star U.val * Y * U.val))
  rw [mul_assoc, normalizedTrace_mul_comm U.val]
  simp only [mul_assoc]

theorem matrixUnitaryConjugation_sub_hsNorm (U : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (matrixUnitaryConjugation U X - X) = hsNorm (U.val * X - X * U.val) := by
  have he : matrixUnitaryConjugation U X - X = (U.val * X - X * U.val) * (U⁻¹).val := by
    change U.val * X * star U.val - X = (U.val * X - X * U.val) * star U.val
    rw [sub_mul, mul_assoc X, U.prop.2, mul_one]
  rw [he, hsNorm_mul_unitary]

variable [NeZero d]

noncomputable def matrixConjugationHilbert (U : UnitaryMatrix d) :
    FiniteMatrixHilbert d →ₗᵢ[ℂ] FiniteMatrixHilbert d where
  toLinearMap := (finiteMatrixHilbertEquiv d).toLinearMap.comp
    ((matrixUnitaryConjugation U).comp (finiteMatrixHilbertEquiv d).symm.toLinearMap)
  norm_map' ξ := by
    obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective ξ
    exact (finiteMatrixHilbert_norm d _).trans
      ((matrixUnitaryConjugation_hsNorm U X).trans (finiteMatrixHilbert_norm d X).symm)

@[simp] theorem matrixConjugationHilbert_embedding (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixConjugationHilbert U (finiteMatrixHilbertEquiv d X) =
      finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U X) := rfl

theorem matrixConjugationHilbert_pairing (U : UnitaryMatrix d) (ξ η : FiniteMatrixHilbert d) :
    inner ℂ (matrixConjugationHilbert U ξ) η = inner ℂ ξ (matrixConjugationHilbert U⁻¹ η) := by
  obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective ξ
  obtain ⟨Y, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective η
  exact matrixUnitaryConjugation_pairing U X Y

theorem matrixConjugationHilbert_sub_norm (U : UnitaryMatrix d) (X : CMatrix d) :
    ‖matrixConjugationHilbert U (finiteMatrixHilbertEquiv d X) - finiteMatrixHilbertEquiv d X‖ =
      hsNorm (U.val * X - X * U.val) := by
  rw [matrixConjugationHilbert_embedding, ← map_sub, finiteMatrixHilbert_norm,
    matrixUnitaryConjugation_sub_hsNorm]

noncomputable def matrixConjugationHilbertEquiv (U : UnitaryMatrix d) :
    FiniteMatrixHilbert d ≃ₗᵢ[ℂ] FiniteMatrixHilbert d where
  __ := matrixConjugationHilbert U
  invFun := matrixConjugationHilbert U⁻¹
  left_inv ξ := by
    obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective ξ
    change finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U⁻¹ (matrixUnitaryConjugation U X)) =
      finiteMatrixHilbertEquiv d X
    rw [matrixUnitaryConjugation_inv]
  right_inv ξ := by
    obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective ξ
    change finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U (matrixUnitaryConjugation U⁻¹ X)) =
      finiteMatrixHilbertEquiv d X
    simpa only [inv_inv] using
      congrArg (finiteMatrixHilbertEquiv d) (matrixUnitaryConjugation_inv U⁻¹ X)

@[simp] theorem matrixConjugationHilbertEquiv_apply (U : UnitaryMatrix d) (ξ : FiniteMatrixHilbert d) :
    matrixConjugationHilbertEquiv U ξ = matrixConjugationHilbert U ξ := rfl

@[simp] theorem matrixConjugationHilbertEquiv_symm_apply (U : UnitaryMatrix d) (ξ : FiniteMatrixHilbert d) :
    (matrixConjugationHilbertEquiv U).symm ξ = matrixConjugationHilbert U⁻¹ ξ := rfl

end MIPStar.Connes.AltPort

/- Gao–Yu–Zhi, ThomGame/Analysis/RectangularHilbertSchmidt.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port. -/


/-!
# Rectangular Hilbert--Schmidt norms with a fixed normalization

The denominator is an explicit natural number, independent of the
row and column index types. This preserves the original matrix
normalization when passing to rectangular maps and auxiliary sums.
-/

namespace MIPStar.Connes.AltPort

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

noncomputable def rectHSNorm (r : Nat) (A : Matrix ι κ ℂ) : ℝ := ‖A‖ / Real.sqrt r

theorem rectHSNorm_nonneg (r : Nat) (A : Matrix ι κ ℂ) : 0 ≤ rectHSNorm r A :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

@[simp] theorem rectHSNorm_zero (r : Nat) : rectHSNorm r (0 : Matrix ι κ ℂ) = 0 := by
  simp [rectHSNorm]

theorem rectHSNorm_add_le (r : Nat) (A B : Matrix ι κ ℂ) :
    rectHSNorm r (A + B) ≤ rectHSNorm r A + rectHSNorm r B := by
  unfold rectHSNorm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem rectHSNorm_sub_comm (r : Nat) (A B : Matrix ι κ ℂ) :
    rectHSNorm r (A - B) = rectHSNorm r (B - A) := by
  simp only [rectHSNorm, norm_sub_rev A B]

@[simp] theorem rectHSNorm_smul (r : Nat) (c : ℂ) (A : Matrix ι κ ℂ) :
    rectHSNorm r (c • A) = ‖c‖ * rectHSNorm r A := by
  simp only [rectHSNorm, norm_smul, mul_div_assoc]

@[simp] theorem rectHSNorm_conjTranspose (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r Aᴴ = rectHSNorm r A := by
  simp only [rectHSNorm, Matrix.frobenius_norm_conjTranspose]

theorem rectHSNorm_sq (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / r := by
  have hn : ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
  have hs : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [rectHSNorm, hn, div_pow, Real.sq_sqrt hs, Real.sq_sqrt (Nat.cast_nonneg r)]

theorem rectangular_trace_gram (A : Matrix ι κ ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_comm

theorem rectHSNorm_eq_sqrt_gram (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r A = Real.sqrt ((Aᴴ * A).trace.re / r) := by
  rw [rectangular_trace_gram, Complex.ofReal_re, ← rectHSNorm_sq]
  exact (Real.sqrt_sq (rectHSNorm_nonneg r A)).symm

theorem rectHSNorm_unitary_mul [DecidableEq ι] (r : Nat) (U : Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι κ ℂ) : rectHSNorm r (U.val * A) = rectHSNorm r A := by
  have hU : U.valᴴ * U.val = 1 := U.prop.1
  have he : (U.val * A)ᴴ * (U.val * A) = Aᴴ * A := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val A,
      hU, Matrix.one_mul]
  rw [rectHSNorm_eq_sqrt_gram, he, ← rectHSNorm_eq_sqrt_gram]

theorem rectHSNorm_mul_unitary [DecidableEq κ] (r : Nat) (A : Matrix ι κ ℂ)
    (U : Matrix.unitaryGroup κ ℂ) : rectHSNorm r (A * U.val) = rectHSNorm r A := by
  rw [← rectHSNorm_conjTranspose r (A * U.val), conjTranspose_mul]
  change rectHSNorm r ((U⁻¹).val * Aᴴ) = _
  rw [rectHSNorm_unitary_mul, rectHSNorm_conjTranspose]

theorem rectHSNorm_two_unitaries [DecidableEq ι] [DecidableEq κ] (r : Nat)
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) (A : Matrix ι κ ℂ) :
    rectHSNorm r (U.val * A * V.val) = rectHSNorm r A := by
  rw [rectHSNorm_mul_unitary, rectHSNorm_unitary_mul]

theorem rectHSNorm_eq_hsNorm {d : Nat} (A : CMatrix d) : rectHSNorm d A = hsNorm A := rfl

theorem rectHSNorm_eq_zero_iff {r : Nat} (hr : 0 < r) (A : Matrix ι κ ℂ) :
    rectHSNorm r A = 0 ↔ A = 0 := by
  rw [rectHSNorm, div_eq_zero_iff]
  simp only [Real.sqrt_eq_zero', Nat.cast_nonpos, norm_eq_zero]
  simp [Nat.ne_of_gt hr]

end MIPStar.Connes.AltPort
