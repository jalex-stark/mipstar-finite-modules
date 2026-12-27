import LeanMipstar.ParRep.Section4Basic
import LeanMipstar.ParRep.Section3

/-!
# BVY Section 4.4, operator part: `claim:good-i-2` for a single `r_{-i}`

Bavarian–Vidick–Yuen, anchored parallel repetition (`scratch/refs/bvy/anchoring-arxiv.tex`),
proof of `prop:local_unitaries` (lines 1445–1565). This file proves, for one fixed `r_{-i}`, the
deterministic inequalities behind `claim:good-i-2` (line 1478):

* `vnorm_sqrt_kron_le`: from `P ≤ c M`, `‖(P^{1/2} ⊗ D) ψ‖ ≤ √c ‖(M^{1/2} ⊗ D) ψ‖`;
* `core_22_3`: eq. (22-3) combined with the triangle inequality of the paper (unnormalised states);
* `claim_good_i_2_pointwise`: the same for the normalised states `Φ̃`, with the error terms
  `|1 - γ_{s,y}/γ_{⊥,⊥}|` of `eq:local_unitaries-0`, `eq:local_unitaries-0b`.

Deviation from the paper's route (same inequality): the paper rewrites
`Φ_{⊥,y} = (A_⊥^{1/2} A_{⊥/x}^{-1/2} ⊗ I) Φ_{⊥/x,y}` and bounds the operator norm of
`A_⊥^{1/2} A_{⊥/x}^{-1/2}`. We use instead the equivalent quadratic-form bound
`‖(A_⊥^{1/2} ⊗ D) ψ‖² = ⟨ψ|A_⊥ ⊗ D†D|ψ⟩ ≤ η⁻¹ ⟨ψ|A_{⊥/x} ⊗ D†D|ψ⟩` (from
`eq:states-operators-3a`), which needs no pseudo-inverse or range argument.
-/

open scoped Kronecker MatrixOrder ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace BVY4

namespace L44

open BVYStates

section Op

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- `A ⊗ (B₁ - B₂) = A ⊗ B₁ - A ⊗ B₂`. -/
theorem kron_sub_right {κ κ₂ : Type*} (A : Matrix κ κ ℂ) (B₁ B₂ : Matrix κ₂ κ₂ ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext i j; simp [kroneckerMap_apply, mul_sub]

/-- `(A₁ - A₂) ⊗ B = A₁ ⊗ B - A₂ ⊗ B`. -/
theorem kron_sub_left {κ κ₂ : Type*} (A₁ A₂ : Matrix κ κ ℂ) (B : Matrix κ₂ κ₂ ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext i j; simp [kroneckerMap_apply, sub_mul]

/-- `‖M ψ‖² = Re ⟨ψ| M†M |ψ⟩`. -/
theorem vnorm_mulVec_sq {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (ψ : κ → ℂ) :
    vnorm (M *ᵥ ψ) ^ 2 = (star ψ ⬝ᵥ (Mᴴ * M) *ᵥ ψ).re := by
  rw [vnorm_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- `(S^{1/2} ⊗ D)† (S^{1/2} ⊗ D) = S ⊗ D†D` for `S ⪰ 0`. -/
theorem sqrt_kron_sq {S : Matrix ιA ιA ℂ} (hS : S.PosSemidef) (D : Matrix ιB ιB ℂ) :
    (CFC.sqrt S ⊗ₖ D)ᴴ * (CFC.sqrt S ⊗ₖ D) = S ⊗ₖ (Dᴴ * D) := by
  have hSn : 0 ≤ S := hS.nonneg
  have h1 : (CFC.sqrt S)ᴴ = CFC.sqrt S := (CFC.sqrt_nonneg S).posSemidef.1
  rw [conjTranspose_kronecker, h1, ← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self S]

/-- The quadratic-form version of `‖A_⊥^{1/2} A_{⊥/x}^{-1/2}‖ ≤ η^{-1/2}` (line 1525):
if `P ≤ c M` (`P, M ⪰ 0`, `c ≥ 0`) then `‖(P^{1/2} ⊗ D) ψ‖ ≤ √c ‖(M^{1/2} ⊗ D) ψ‖`. -/
theorem vnorm_sqrt_kron_le {P M : Matrix ιA ιA ℂ} (hP : P.PosSemidef) (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (hle : P ≤ ((c : ℝ) : ℂ) • M) (D : Matrix ιB ιB ℂ)
    (ψ : ιA × ιB → ℂ) :
    vnorm ((CFC.sqrt P ⊗ₖ D) *ᵥ ψ) ≤ √c * vnorm ((CFC.sqrt M ⊗ₖ D) *ᵥ ψ) := by
  have h1 := vnorm_mulVec_sq (CFC.sqrt P ⊗ₖ D) ψ
  have h2 := vnorm_mulVec_sq (CFC.sqrt M ⊗ₖ D) ψ
  rw [sqrt_kron_sq hP] at h1
  rw [sqrt_kron_sq hM] at h2
  have hpsd : ((((c : ℝ) : ℂ) • M - P) ⊗ₖ (Dᴴ * D)).PosSemidef :=
    (Matrix.le_iff.mp hle).kronecker (posSemidef_conjTranspose_mul_self D)
  have hnn := hpsd.re_dotProduct_nonneg ψ
  have hexp : (star ψ ⬝ᵥ ((((c : ℝ) : ℂ) • M - P) ⊗ₖ (Dᴴ * D)) *ᵥ ψ).re =
      c * (star ψ ⬝ᵥ (M ⊗ₖ (Dᴴ * D)) *ᵥ ψ).re - (star ψ ⬝ᵥ (P ⊗ₖ (Dᴴ * D)) *ᵥ ψ).re := by
    simp only [kron_sub_left, smul_kronecker, sub_mulVec, smul_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  have hnn' : 0 ≤ (star ψ ⬝ᵥ ((((c : ℝ) : ℂ) • M - P) ⊗ₖ (Dᴴ * D)) *ᵥ ψ).re := hnn
  have hsq : vnorm ((CFC.sqrt P ⊗ₖ D) *ᵥ ψ) ^ 2 ≤
      (√c * vnorm ((CFC.sqrt M ⊗ₖ D) *ᵥ ψ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc, h1, h2]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _)) hsq

/-- `(I ⊗ W) Φ_{S,y} - Φ_{S,⊥} = (S^{1/2} ⊗ (W B_y^{1/2} - B_⊥^{1/2})) ψ`. -/
theorem oneW_sub (S : Matrix ιA ιA ℂ) (W Bb By : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ W) *ᵥ phiState S By ψ - phiState S Bb ψ =
      (CFC.sqrt S ⊗ₖ (W * CFC.sqrt By - CFC.sqrt Bb)) *ᵥ ψ := by
  rw [phiState, phiState, mulVec_mulVec, ← mul_kronecker_mul, one_mul, ← sub_mulVec,
    kron_sub_right]

/-- BVY eq. (22-3) followed by the triangle inequality (lines 1500–1545), for unnormalised
states: `‖(U ⊗ V) Φ_{⊥,⊥} - Φ_{x,y}‖ ≤ ‖(I ⊗ V) Φ_{⊥,⊥} - Φ_{⊥,y}‖
+ ‖(U ⊗ I) Φ_{⊥,⊥} - Φ_{x,⊥}‖ + 2 η^{-1/2} ‖(I ⊗ W) Φ_{⊥/x,y} - Φ_{⊥/x,⊥}‖`
(`Pb = A_⊥`, `Px = A_x`, `Bb = B_⊥`, `By = B_y`, `W = V_{x,y}`; `0 < η ≤ 1/2`). -/
theorem core_22_3 {Pb Px : Matrix ιA ιA ℂ} (Bb By : Matrix ιB ιB ℂ) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 2) (hPb : Pb.PosSemidef) (hPx : Px.PosSemidef)
    (U : Matrix.unitaryGroup ιA ℂ) (V W : Matrix.unitaryGroup ιB ℂ) (ψ : ιA × ιB → ℂ) :
    vnorm (((U : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) *ᵥ phiState Pb Bb ψ -
        phiState Px By ψ) ≤
      vnorm (((1 : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) *ᵥ phiState Pb Bb ψ -
          phiState Pb By ψ) +
        vnorm (((U : Matrix ιA ιA ℂ) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ phiState Pb Bb ψ -
          phiState Px Bb ψ) +
        2 * √(η⁻¹) * vnorm (((1 : Matrix ιA ιA ℂ) ⊗ₖ (W : Matrix ιB ιB ℂ)) *ᵥ
            phiState (mixOp η Pb Px) By ψ - phiState (mixOp η Pb Px) Bb ψ) := by
  set Uk : Matrix ιA ιA ℂ := (U : Matrix ιA ιA ℂ) with hUk
  set Vk : Matrix ιB ιB ℂ := (V : Matrix ιB ιB ℂ)
  set Wk : Matrix ιB ιB ℂ := (W : Matrix ιB ιB ℂ)
  set Q := mixOp η Pb Px
  have hQ : Q.PosSemidef :=
    (hPb.smul (by exact_mod_cast hη0.le)).add
      (hPx.smul (by exact_mod_cast (by linarith : (0:ℝ) ≤ 1 - η)))
  -- step A
  have hA : (Uk ⊗ₖ Vk) *ᵥ phiState Pb Bb ψ - phiState Px By ψ =
      (Uk ⊗ₖ 1) *ᵥ ((1 ⊗ₖ Vk) *ᵥ phiState Pb Bb ψ - phiState Pb By ψ) +
        ((Uk ⊗ₖ 1) *ᵥ phiState Pb By ψ - phiState Px By ψ) := by
    simp only [mulVec_sub, mulVec_mulVec, ← mul_kronecker_mul, one_mul, mul_one]
    abel
  -- step B
  have hB : (1 ⊗ₖ Wk) *ᵥ ((Uk ⊗ₖ 1) *ᵥ phiState Pb By ψ - phiState Px By ψ) =
      ((Uk ⊗ₖ 1) *ᵥ phiState Pb Bb ψ - phiState Px Bb ψ) +
        ((Uk ⊗ₖ 1) *ᵥ ((1 ⊗ₖ Wk) *ᵥ phiState Pb By ψ - phiState Pb Bb ψ) -
          ((1 ⊗ₖ Wk) *ᵥ phiState Px By ψ - phiState Px Bb ψ)) := by
    simp only [mulVec_sub, mulVec_mulVec, ← mul_kronecker_mul, one_mul, mul_one]
    abel
  set D := Wk * CFC.sqrt By - CFC.sqrt Bb
  have hb1 : vnorm ((1 ⊗ₖ Wk) *ᵥ phiState Pb By ψ - phiState Pb Bb ψ) ≤
      √(η⁻¹) * vnorm ((1 ⊗ₖ Wk) *ᵥ phiState Q By ψ - phiState Q Bb ψ) := by
    rw [oneW_sub, oneW_sub]
    exact vnorm_sqrt_kron_le hPb hQ (inv_nonneg.mpr hη0.le)
      (BVYStatesG.states_operators_3a hη0 (by linarith) hPx) D ψ
  have hb2 : vnorm ((1 ⊗ₖ Wk) *ᵥ phiState Px By ψ - phiState Px Bb ψ) ≤
      √(η⁻¹) * vnorm ((1 ⊗ₖ Wk) *ᵥ phiState Q By ψ - phiState Q Bb ψ) := by
    rw [oneW_sub, oneW_sub]
    refine (vnorm_sqrt_kron_le hPx hQ (inv_nonneg.mpr (by linarith : (0:ℝ) ≤ 1 - η))
      (BVYStatesG.states_operators_3b hη0.le (by linarith) hPb) D ψ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _)
    exact Real.sqrt_le_sqrt (inv_anti₀ hη0 (by linarith : η ≤ 1 - η))
  have hUnit : ∀ v, vnorm ((Uk ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ v) = vnorm v :=
    fun v => vnorm_kron_one U v
  have hWnit : ∀ v, vnorm (((1 : Matrix ιA ιA ℂ) ⊗ₖ Wk) *ᵥ v) = vnorm v :=
    fun v => vnorm_one_kron W v
  rw [hA]
  refine (vnorm_add_le _ _).trans ?_
  rw [hUnit, ← hWnit ((Uk ⊗ₖ 1) *ᵥ phiState Pb By ψ - phiState Px By ψ), hB]
  have hZ := vnorm_sub_le' ((Uk ⊗ₖ 1) *ᵥ ((1 ⊗ₖ Wk) *ᵥ phiState Pb By ψ - phiState Pb Bb ψ))
    ((1 ⊗ₖ Wk) *ᵥ phiState Px By ψ - phiState Px Bb ψ)
  rw [hUnit] at hZ
  have hsum := vnorm_add_le ((Uk ⊗ₖ 1) *ᵥ phiState Pb Bb ψ - phiState Px Bb ψ)
    ((Uk ⊗ₖ 1) *ᵥ ((1 ⊗ₖ Wk) *ᵥ phiState Pb By ψ - phiState Pb Bb ψ) -
      ((1 ⊗ₖ Wk) *ᵥ phiState Px By ψ - phiState Px Bb ψ))
  linarith

/-- `‖Φ̃‖ ≤ 1`. -/
theorem vnorm_phiTilde_le (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ) (ψ : ιA × ιB → ℂ) :
    vnorm (phiTilde S T ψ) ≤ 1 := by
  by_cases h : gammaN S T ψ = 0
  · rw [phiTilde, vnorm_smul, vnorm_phiState, h]; simp
  · rw [vnorm_phiTilde S T ψ h]

/-- `‖c Φ_{S,T} - Φ̃_{S,T}‖ ≤ |1 - γ_{S,T} c|` for real `c` (`eq:local_unitaries-0`). -/
theorem vnorm_smul_phiState_sub (c : ℝ) (S : Matrix ιA ιA ℂ) (T : Matrix ιB ιB ℂ)
    (ψ : ιA × ιB → ℂ) :
    vnorm (((c : ℝ) : ℂ) • phiState S T ψ - phiTilde S T ψ) ≤ |1 - gammaN S T ψ * c| := by
  by_cases h : gammaN S T ψ = 0
  · have h0 : phiState S T ψ = 0 := vnorm_eq_zero.mp (by rw [vnorm_phiState, h])
    rw [phiTilde, h0]; simp only [smul_zero, sub_zero, vnorm_zero]; exact abs_nonneg _
  · rw [phiState_eq_smul S T ψ h, smul_smul, show ∀ z : ℂ, z • phiTilde S T ψ - phiTilde S T ψ =
      (z - 1) • phiTilde S T ψ from fun z => by rw [sub_smul, one_smul], vnorm_smul,
      vnorm_phiTilde S T ψ h,
      mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, mul_comm]

/-- `‖X - Y‖ ≤ ‖X' - Y'‖ + ‖X - X'‖ + ‖Y - Y'‖`. -/
theorem vnorm_sub_le_four {κ : Type*} [Fintype κ] (X Y X' Y' : κ → ℂ) :
    vnorm (X - Y) ≤ vnorm (X' - Y') + vnorm (X - X') + vnorm (Y - Y') := by
  have h : X - Y = (X' - Y') + ((X - X') - (Y - Y')) := by abel
  rw [h]
  exact (vnorm_add_le _ _).trans (by linarith [vnorm_sub_le' (X - X') (Y - Y')])

/-- Renormalisation (`eq:local_unitaries-0`): for an isometry `M` and `c ≥ 0`,
`‖M Φ̃_a - Φ̃_b‖` and `c ‖M Φ_a - Φ_b‖` differ by at most `|1 - γ_a c| + |1 - γ_b c|`. -/
theorem renorm_le {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (M : Matrix (κA × κB) (κA × κB) ℂ) (hM : ∀ v, vnorm (M *ᵥ v) = vnorm v) {c : ℝ}
    (hc : 0 ≤ c) (Sa Sb : Matrix κA κA ℂ) (Ta Tb : Matrix κB κB ℂ) (ψ : κA × κB → ℂ) :
    vnorm (M *ᵥ phiTilde Sa Ta ψ - phiTilde Sb Tb ψ) ≤
        c * vnorm (M *ᵥ phiState Sa Ta ψ - phiState Sb Tb ψ) +
          |1 - gammaN Sa Ta ψ * c| + |1 - gammaN Sb Tb ψ * c| ∧
      c * vnorm (M *ᵥ phiState Sa Ta ψ - phiState Sb Tb ψ) ≤
        vnorm (M *ᵥ phiTilde Sa Ta ψ - phiTilde Sb Tb ψ) +
          |1 - gammaN Sa Ta ψ * c| + |1 - gammaN Sb Tb ψ * c| := by
  have hcv : c * vnorm (M *ᵥ phiState Sa Ta ψ - phiState Sb Tb ψ) =
      vnorm (M *ᵥ (((c : ℝ) : ℂ) • phiState Sa Ta ψ) - ((c : ℝ) : ℂ) • phiState Sb Tb ψ) := by
    rw [mulVec_smul, ← smul_sub, vnorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc]
  have ha : vnorm (M *ᵥ (((c : ℝ) : ℂ) • phiState Sa Ta ψ) - M *ᵥ phiTilde Sa Ta ψ) ≤
      |1 - gammaN Sa Ta ψ * c| := by
    rw [← mulVec_sub, hM]; exact vnorm_smul_phiState_sub c Sa Ta ψ
  have hb := vnorm_smul_phiState_sub c Sb Tb ψ
  rw [hcv]
  constructor
  · have h := vnorm_sub_le_four (M *ᵥ phiTilde Sa Ta ψ) (phiTilde Sb Tb ψ)
      (M *ᵥ (((c : ℝ) : ℂ) • phiState Sa Ta ψ)) (((c : ℝ) : ℂ) • phiState Sb Tb ψ)
    have e1 := vnorm_sub_comm (M *ᵥ phiTilde Sa Ta ψ) (M *ᵥ (((c : ℝ) : ℂ) • phiState Sa Ta ψ))
    have e2 := vnorm_sub_comm (phiTilde Sb Tb ψ) (((c : ℝ) : ℂ) • phiState Sb Tb ψ)
    linarith
  · have h := vnorm_sub_le_four (M *ᵥ (((c : ℝ) : ℂ) • phiState Sa Ta ψ))
      (((c : ℝ) : ℂ) • phiState Sb Tb ψ) (M *ᵥ phiTilde Sa Ta ψ) (phiTilde Sb Tb ψ)
    linarith

/-- `|1 - g/g| ≤ |1 - γ/g|` for every `γ` (both sides are `1` when `g = 0`). -/
theorem abs_one_sub_self_div_le (g γ : ℝ) : |1 - g * g⁻¹| ≤ |1 - γ * g⁻¹| := by
  by_cases h : g = 0
  · simp [h]
  · rw [mul_inv_cancel₀ h, sub_self, abs_zero]; exact abs_nonneg _

/-- `claim:good-i-2` for one `r_{-i}` and one `(x, y)`, normalised states (lines 1478–1560):
with `g = γ_{⊥,⊥}` and `e(γ) = |1 - γ/g|`,
`‖(U ⊗ V) Φ̃_{⊥,⊥} - Φ̃_{x,y}‖ ≤ ‖(I ⊗ V) Φ̃_{⊥,⊥} - Φ̃_{⊥,y}‖ + ‖(U ⊗ I) Φ̃_{⊥,⊥} - Φ̃_{x,⊥}‖
+ 2η^{-1/2} ‖(I ⊗ W) Φ̃_{⊥/x,y} - Φ̃_{⊥/x,⊥}‖ + 4 e(γ_{x,y}) + e(γ_{⊥,y}) + e(γ_{x,⊥})
+ 2η^{-1/2} (e(γ_{⊥/x,y}) + e(γ_{⊥/x,⊥}))`. -/
theorem claim_good_i_2_pointwise {Pb Px : Matrix ιA ιA ℂ} (Bb By : Matrix ιB ιB ℂ) {η : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hPb : Pb.PosSemidef) (hPx : Px.PosSemidef)
    (U : Matrix.unitaryGroup ιA ℂ) (V W : Matrix.unitaryGroup ιB ℂ) (ψ : ιA × ιB → ℂ) :
    vnorm (((U : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) *ᵥ phiTilde Pb Bb ψ -
        phiTilde Px By ψ) ≤
      vnorm (((1 : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) *ᵥ phiTilde Pb Bb ψ -
          phiTilde Pb By ψ) +
        vnorm (((U : Matrix ιA ιA ℂ) ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ phiTilde Pb Bb ψ -
          phiTilde Px Bb ψ) +
        2 * √(η⁻¹) * vnorm (((1 : Matrix ιA ιA ℂ) ⊗ₖ (W : Matrix ιB ιB ℂ)) *ᵥ
            phiTilde (mixOp η Pb Px) By ψ - phiTilde (mixOp η Pb Px) Bb ψ) +
        (4 * |1 - gammaN Px By ψ * (gammaN Pb Bb ψ)⁻¹| +
          |1 - gammaN Pb By ψ * (gammaN Pb Bb ψ)⁻¹| +
          |1 - gammaN Px Bb ψ * (gammaN Pb Bb ψ)⁻¹| +
          2 * √(η⁻¹) * (|1 - gammaN (mixOp η Pb Px) By ψ * (gammaN Pb Bb ψ)⁻¹| +
            |1 - gammaN (mixOp η Pb Px) Bb ψ * (gammaN Pb Bb ψ)⁻¹|)) := by
  set c := (gammaN Pb Bb ψ)⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.mpr (gammaN_nonneg _ _ _)
  have e0 := abs_one_sub_self_div_le (gammaN Pb Bb ψ) (gammaN Px By ψ)
  have h0 := (renorm_le _ (vnorm_kron_unitary U V) hc0 Pb Px Bb By ψ).1
  have hV := (renorm_le _ (vnorm_one_kron V) hc0 Pb Pb Bb By ψ).2
  have hU := (renorm_le _ (vnorm_kron_one U) hc0 Pb Px Bb Bb ψ).2
  have hW := (renorm_le _ (vnorm_one_kron W) hc0 (mixOp η Pb Px) (mixOp η Pb Px) By Bb ψ).2
  have hcore := core_22_3 Bb By hη0 hη hPb hPx U V W ψ
  have hcore' := mul_le_mul_of_nonneg_left hcore hc0
  have hs : 0 ≤ 2 * √(η⁻¹) := by positivity
  have hW' := mul_le_mul_of_nonneg_left hW hs
  nlinarith [hW', hcore', h0, hV, hU, e0]

end Op

end L44

end BVY4

end MIPStar
