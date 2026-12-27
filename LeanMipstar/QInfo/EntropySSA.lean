import LeanMipstar.QInfo.EntropyIso
import LeanMipstar.QInfo.Mono.Main

/-!
# Strong subadditivity (BVY `prop:ssa`, line 915)

`I(A:B|C)_ρ = I(A:BC)_ρ - I(A:C)_ρ ≥ 0`. We reindex `A ⊗ (B ⊗ C)` as `(A ⊗ C) ⊗ B`, so that
`traceMid` becomes `traceB`, and apply monotonicity of relative entropy under partial trace to
`D(ρ^{ABC} ‖ ρ^A ⊗ ρ^{BC})`.

* `condMutualInfo_nonneg_of`: from the hypothesis `RelEntropyMonotone`.
* `condMutualInfo_nonneg`: unconditional, through `relEntropyMonotone` (`Mono/Main.lean`).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

section Reindex

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma posSemidef_reindex (e : n ≃ m) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (reindex e e ρ).PosSemidef := by
  rw [reindex_eq_conj]; exact hρ.mul_mul_conjTranspose_same _

lemma trace_reindex_eq (e : n ≃ m) (ρ : Matrix n n ℂ) : (reindex e e ρ).trace = ρ.trace := by
  rw [reindex_eq_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, equivMatrix_isometry,
    Matrix.one_mul]

lemma isDensity_reindex (e : n ≃ m) {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    IsDensity (reindex e e ρ) :=
  ⟨posSemidef_reindex e hρ.1, by rw [trace_reindex_eq, hρ.2]⟩

end Reindex

section Tripartite

variable {ιA ιB ιC : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The relabelling `A ⊗ (B ⊗ C) ≃ (A ⊗ C) ⊗ B`. -/
def ssaEquiv (ιA ιB ιC : Type*) : ιA × (ιB × ιC) ≃ (ιA × ιC) × ιB where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun q := (q.1.1, (q.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma traceB_reindex_ssa (ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ) :
    traceB (reindex (ssaEquiv ιA ιB ιC) (ssaEquiv ιA ιB ιC) ρ) = traceMid ρ := by
  ext i j
  simp [traceB_apply, traceMid, ssaEquiv]

lemma traceB_reindex_kronecker (X : Matrix ιA ιA ℂ) (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    traceB (reindex (ssaEquiv ιA ιB ιC) (ssaEquiv ιA ιB ιC) (X ⊗ₖ Y)) = X ⊗ₖ traceA Y := by
  ext i j
  simp [traceB_apply, traceA_apply, ssaEquiv, kroneckerMap_apply, Finset.mul_sum]

lemma traceB_traceMid (ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ) :
    traceB (traceMid ρ) = traceB ρ := by
  ext i j
  simp only [traceB_apply, traceMid, of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma traceA_traceMid (ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ) :
    traceA (traceMid ρ) = traceA (traceA ρ) := by
  ext i j
  simp only [traceA_apply, traceMid, of_apply]
  rw [Finset.sum_comm]

lemma mutualInfo_eq_coe {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hρ : ρ.PosSemidef) :
    mutualInfo ρ = (relEntReal ρ (traceB ρ ⊗ₖ traceA ρ) : EReal) := by
  rw [mutualInfo, relEnt, if_pos (suppLE_kron hρ (PosSemidef.traceB hρ).1
    (PosSemidef.traceA hρ).1 (suppLE_refl _) (suppLE_refl _))]

end Tripartite

section SSA

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- `I(A:C) ≤ I(A:BC)`, from monotonicity of relative entropy under partial trace. -/
theorem mutualInfo_traceMid_le_of (hM : RelEntropyMonotone)
    {ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ} (hρ : IsDensity ρ) :
    mutualInfo (traceMid ρ) ≤ mutualInfo ρ := by
  set e := ssaEquiv ιA ιB ιC
  have hS : IsDensity (traceB ρ ⊗ₖ traceA ρ) :=
    ⟨(PosSemidef.traceB hρ.1).kronecker (PosSemidef.traceA hρ.1), by
      rw [trace_kronecker, (IsDensity.traceB hρ).2, (IsDensity.traceA hρ).2, mul_one]⟩
  have key := hM _ _ (reindex e e ρ) (reindex e e (traceB ρ ⊗ₖ traceA ρ))
    (isDensity_reindex e hρ) (isDensity_reindex e hS)
  rw [traceB_reindex_ssa, traceB_reindex_kronecker, relEnt_reindex e hρ.isHermitian
    hS.isHermitian] at key
  rw [mutualInfo, traceB_traceMid, traceA_traceMid]
  exact key

/-- **`prop:ssa`** (BVY line 915, strong subadditivity), conditional on monotonicity of relative
entropy: `I(A:B|C)_ρ ≥ 0` for every tripartite state on `A ⊗ (B ⊗ C)`. -/
theorem condMutualInfo_nonneg_of (hM : RelEntropyMonotone)
    {ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ} (hρ : IsDensity ρ) :
    0 ≤ condMutualInfo ρ := by
  have h := mutualInfo_traceMid_le_of hM hρ
  have hm : (traceMid ρ).PosSemidef := by
    rw [← traceB_reindex_ssa]; exact PosSemidef.traceB (posSemidef_reindex _ hρ.1)
  rw [condMutualInfo, mutualInfo_eq_coe hρ.1, mutualInfo_eq_coe hm] at *
  rw [← EReal.coe_sub, EReal.coe_nonneg, sub_nonneg]
  exact EReal.coe_le_coe_iff.1 h

/-- **`prop:ssa`** (BVY line 915, strong subadditivity of quantum conditional mutual
information): `I(A:B|C)_ρ ≥ 0` for every tripartite state on `A ⊗ (B ⊗ C)`. -/
theorem condMutualInfo_nonneg {ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ}
    (hρ : IsDensity ρ) : 0 ≤ condMutualInfo ρ :=
  condMutualInfo_nonneg_of relEntropyMonotone hρ

/-- `I(A:C)_ρ ≤ I(A:BC)_ρ` (unconditional). -/
theorem mutualInfo_traceMid_le {ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ}
    (hρ : IsDensity ρ) : mutualInfo (traceMid ρ) ≤ mutualInfo ρ :=
  mutualInfo_traceMid_le_of relEntropyMonotone hρ

end SSA

end MIPStar.QInfo
