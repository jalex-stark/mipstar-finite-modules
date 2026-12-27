import LeanMipstar.QInfo.EntropyGibbs

/-!
# Isometric and reindexing invariance of entropies (BVY, Section 4.1)

* `cfc_conj_isometry`: `f(V σ Vᴴ) = V f(σ) Vᴴ` for an isometry `V` (`Vᴴ V = 1`) and `f 0 = 0`.
* `relEnt_conj_isometry`, `vnEntropy_conj_isometry`.
* `relEnt_reindex`, `vnEntropy_reindex`: invariance under relabelling the basis by an `Equiv`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma conj_mulVec_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (A : Matrix n n ℂ)
    (v : n → ℂ) : (V * A * Vᴴ) *ᵥ (V *ᵥ v) = V *ᵥ (A *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  simp only [Matrix.mul_assoc]
  rw [hV, Matrix.mul_one]

lemma isometry_mulVec_cancel {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (v : n → ℂ) :
    Vᴴ *ᵥ (V *ᵥ v) = v := by
  rw [mulVec_mulVec, hV, one_mulVec]

/-- For an isometry `V` (`Vᴴ V = 1`), a Hermitian `σ` and `f 0 = 0`,
`f(V σ Vᴴ) = V f(σ) Vᴴ`. -/
theorem cfc_conj_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f (V * σ * Vᴴ) = V * cfc f σ * Vᴴ := by
  have hW : (V * σ * Vᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose V hσ
  set G := eigenONB hW
  refine G.toONB.ext_mulVec fun i => ?_
  change cfc f (V * σ * Vᴴ) *ᵥ G.vec i = (V * cfc f σ * Vᴴ) *ᵥ G.vec i
  rw [G.cfc_mulVec hW]
  have hg := G.eigen i
  -- `Vᴴ g` is an eigenvector of `σ`
  have he : σ *ᵥ (Vᴴ *ᵥ G.vec i) = ((G.val i : ℝ) : ℂ) • (Vᴴ *ᵥ G.vec i) := by
    have : Vᴴ *ᵥ ((V * σ * Vᴴ) *ᵥ G.vec i) = σ *ᵥ (Vᴴ *ᵥ G.vec i) := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul,
        ← mulVec_mulVec]
    rw [← this, hg, mulVec_smul]
  rw [← mulVec_mulVec, ← mulVec_mulVec, cfc_mulVec_of_eigen hσ f he, mulVec_smul]
  by_cases h0 : G.val i = 0
  · rw [h0, hf]; simp
  · congr 1
    have hc : ((G.val i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    have hg' : G.vec i = ((G.val i : ℝ) : ℂ)⁻¹ • ((V * σ * Vᴴ) *ᵥ G.vec i) := by
      rw [hg, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hW' : (V * σ * Vᴴ) *ᵥ G.vec i = V *ᵥ (σ *ᵥ (Vᴴ *ᵥ G.vec i)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have key : V *ᵥ (Vᴴ *ᵥ G.vec i) = G.vec i := by
      conv_lhs => rw [hg', hW', mulVec_smul, isometry_mulVec_cancel hV]
      conv_rhs => rw [hg', hW']
      rw [mulVec_smul]
    first | exact key | exact key.symm

lemma logM_conj_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) : logM (V * σ * Vᴴ) = V * logM σ * Vᴴ :=
  cfc_conj_isometry hV hσ _ (Real.logb_zero)

lemma trace_conj_isometry_mul {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (A B : Matrix n n ℂ) :
    ((V * A * Vᴴ) * (V * B * Vᴴ)).trace = (A * B).trace := by
  have : (V * A * Vᴴ) * (V * B * Vᴴ) = V * (A * B) * Vᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

lemma suppLE_conj_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {ρ σ : Matrix n n ℂ} :
    SuppLE (V * ρ * Vᴴ) (V * σ * Vᴴ) ↔ SuppLE ρ σ := by
  constructor
  · intro h v hv
    have h1 := h (V *ᵥ v) (by rw [conj_mulVec_isometry hV, hv, mulVec_zero])
    rw [conj_mulVec_isometry hV] at h1
    have := congrArg (Vᴴ *ᵥ ·) h1
    simpa only [isometry_mulVec_cancel hV, mulVec_zero] using this
  · intro h w hw
    have h1 : σ *ᵥ (Vᴴ *ᵥ w) = 0 := by
      have := congrArg (Vᴴ *ᵥ ·) hw
      simp only [mulVec_zero] at this
      rw [← this, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h _ h1, mulVec_zero]

/-- Relative entropy is invariant under conjugation by an isometry. -/
theorem relEnt_conj_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    relEnt (V * ρ * Vᴴ) (V * σ * Vᴴ) = relEnt ρ σ := by
  have : relEntReal (V * ρ * Vᴴ) (V * σ * Vᴴ) = relEntReal ρ σ := by
    rw [relEntReal_eq_sub, relEntReal_eq_sub, logM_conj_isometry hV hρ,
      logM_conj_isometry hV hσ, trace_conj_isometry_mul hV, trace_conj_isometry_mul hV]
  by_cases h : SuppLE ρ σ
  · rw [relEnt, relEnt, if_pos h, if_pos ((suppLE_conj_isometry hV).2 h), this]
  · rw [relEnt, relEnt, if_neg h, if_neg fun h' => h ((suppLE_conj_isometry hV).1 h')]

/-- Von Neumann entropy is invariant under conjugation by an isometry. -/
theorem vnEntropy_conj_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) : vnEntropy (V * ρ * Vᴴ) = vnEntropy ρ := by
  rw [vnEntropy, vnEntropy, logM_conj_isometry hV hρ, trace_conj_isometry_mul hV]

/-- The permutation matrix of an equivalence `e : n ≃ m`. -/
def equivMatrix (e : n ≃ m) : Matrix m n ℂ := Matrix.of fun i j => if e.symm i = j then 1 else 0

lemma equivMatrix_isometry (e : n ≃ m) : (equivMatrix e)ᴴ * equivMatrix e = 1 := by
  ext i j
  simp only [mul_apply, conjTranspose_apply, equivMatrix, of_apply, one_apply]
  rw [Finset.sum_eq_single (e i)]
  · by_cases h : i = j <;> simp [h]
  · intro b _ hb
    have : e.symm b ≠ i := fun h => hb (by rw [← h, Equiv.apply_symm_apply])
    simp [this]
  · simp

lemma reindex_eq_conj (e : n ≃ m) (ρ : Matrix n n ℂ) :
    reindex e e ρ = equivMatrix e * ρ * (equivMatrix e)ᴴ := by
  ext i j
  simp only [reindex_apply, submatrix_apply, mul_apply, equivMatrix, of_apply,
    conjTranspose_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)] <;> simp (config := {contextual := true}) [eq_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Relative entropy is invariant under relabelling the basis by an `Equiv`. -/
theorem relEnt_reindex (e : n ≃ m) {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) : relEnt (reindex e e ρ) (reindex e e σ) = relEnt ρ σ := by
  rw [reindex_eq_conj, reindex_eq_conj, relEnt_conj_isometry (equivMatrix_isometry e) hρ hσ]

/-- Von Neumann entropy is invariant under relabelling the basis by an `Equiv`. -/
theorem vnEntropy_reindex (e : n ≃ m) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    vnEntropy (reindex e e ρ) = vnEntropy ρ := by
  rw [reindex_eq_conj, vnEntropy_conj_isometry (equivMatrix_isometry e) hρ]

end MIPStar.QInfo
