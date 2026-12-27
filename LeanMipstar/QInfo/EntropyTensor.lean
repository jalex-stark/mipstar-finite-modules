import LeanMipstar.QInfo.EntropyMI

/-!
# Tensor products for entropies (BVY, Section 4.1)

* `logM_kronecker`: `log(σ ⊗ τ) = log σ ⊗ supp τ + supp σ ⊗ log τ` (used in BVY line 1005).
* `trace_mul_logM_kronecker`: `Tr ρ log(σ ⊗ τ) = Tr ρ^A log σ + Tr ρ^B log τ` under support
  conditions, with the support lemmas `suppLE_kron`, `suppLE_traceB_of_kron`.

Isometric and unitary invariance and reindexing are in `EntropyIso.lean`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

variable {n m k l : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-! ### Product vectors and product bases -/

/-- The product vector `u ⊗ v`. -/
def kronVec (u : n → ℂ) (v : m → ℂ) : n × m → ℂ := fun p => u p.1 * v p.2

lemma kronecker_mulVec_kronVec (A : Matrix n n ℂ) (B : Matrix m m ℂ) (u : n → ℂ) (v : m → ℂ) :
    (A ⊗ₖ B) *ᵥ kronVec u v = kronVec (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronVec, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma star_kronVec_dotProduct (u u' : n → ℂ) (v v' : m → ℂ) :
    star (kronVec u v) ⬝ᵥ kronVec u' v' = (star u ⬝ᵥ u') * (star v ⬝ᵥ v') := by
  simp only [dotProduct, kronVec, Fintype.sum_prod_type, Finset.sum_mul_sum, Pi.star_apply,
    star_mul']
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma kronVec_smul_smul (a b : ℂ) (u : n → ℂ) (v : m → ℂ) :
    kronVec (a • u) (b • v) = (a * b) • kronVec u v := by
  ext p; simp only [kronVec, Pi.smul_apply, smul_eq_mul]; ring

lemma kronVec_add_left (u u' : n → ℂ) (v : m → ℂ) :
    kronVec (u + u') v = kronVec u v + kronVec u' v := by
  ext p; simp only [kronVec, Pi.add_apply]; ring

lemma kronVec_add_right (u : n → ℂ) (v v' : m → ℂ) :
    kronVec u (v + v') = kronVec u v + kronVec u v' := by
  ext p; simp only [kronVec, Pi.add_apply]; ring

/-- The product of two orthonormal bases. -/
def ONB.kron (B : ONB k n) (C : ONB l m) : ONB (k × l) (n × m) where
  vec p := kronVec (B.vec p.1) (C.vec p.2)
  orth p q := by
    rw [star_kronVec_dotProduct, B.orth, C.orth]
    obtain ⟨i, j⟩ := p; obtain ⟨i', j'⟩ := q
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  complete := by
    rw [← one_kronecker_one, ← B.complete, ← C.complete]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, vecMulVec_apply, Fintype.sum_prod_type,
      kronVec, Pi.star_apply, star_mul', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma isHermitian_kronecker {A : Matrix n n ℂ} {B : Matrix m m ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]

/-- The product eigenbasis `uᵢ ⊗ vⱼ` of `A ⊗ B`, with eigenvalues `aᵢ bⱼ`. -/
def EigenONB.kron {A : Matrix n n ℂ} {B : Matrix m m ℂ} (E : EigenONB A k) (F : EigenONB B l) :
    EigenONB (A ⊗ₖ B) (k × l) where
  toONB := E.toONB.kron F.toONB
  val p := E.val p.1 * F.val p.2
  eigen p := by
    change (A ⊗ₖ B) *ᵥ kronVec (E.vec p.1) (F.vec p.2) = _ • kronVec (E.vec p.1) (F.vec p.2)
    rw [kronecker_mulVec_kronVec, E.eigen, F.eigen, kronVec_smul_smul]
    push_cast; rfl

/-- The scalar identity behind the tensor logarithm. -/
lemma logb_mul_eq_supp (p q : ℝ) :
    Real.logb entLogBase (p * q) =
      Real.logb entLogBase p * (if q = 0 then 0 else 1) +
        (if p = 0 then 0 else 1) * Real.logb entLogBase q := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  simp [hp, hq, Real.logb_mul hp hq]

/-- **Tensor logarithm** (BVY line 1005): `log(σ ⊗ τ) = log σ ⊗ supp τ + supp σ ⊗ log τ`. -/
theorem logM_kronecker {σ : Matrix n n ℂ} {τ : Matrix m m ℂ} (hσ : σ.IsHermitian)
    (hτ : τ.IsHermitian) :
    logM (σ ⊗ₖ τ) = logM σ ⊗ₖ suppProj τ + suppProj σ ⊗ₖ logM τ := by
  set E := eigenONB hσ
  set F := eigenONB hτ
  set G := E.kron F
  refine G.ext_mulVec fun p => ?_
  rw [logM, G.cfc_mulVec (isHermitian_kronecker hσ hτ)]
  change _ • kronVec (E.vec p.1) (F.vec p.2) = _ *ᵥ kronVec (E.vec p.1) (F.vec p.2)
  rw [add_mulVec, kronecker_mulVec_kronVec, kronecker_mulVec_kronVec, logM, suppProj,
    logM, suppProj, E.cfc_mulVec hσ, E.cfc_mulVec hσ, F.cfc_mulVec hτ, F.cfc_mulVec hτ,
    kronVec_smul_smul, kronVec_smul_smul, ← add_smul]
  congr 1
  change ((Real.logb entLogBase (E.val p.1 * F.val p.2) : ℝ) : ℂ) = _
  rw [logb_mul_eq_supp]
  push_cast; ring

/-! ### Kernels and supports of bipartite states -/

section Bipartite

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

lemma dotProduct_conj_mulVec (V : Matrix m n ℂ) (ρ : Matrix m m ℂ) (w : n → ℂ) :
    star w ⬝ᵥ ((Vᴴ * ρ * V) *ᵥ w) = star (V *ᵥ w) ⬝ᵥ (ρ *ᵥ (V *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]

/-- If `∑ₓ Vₓᴴ ρ Vₓ` kills `w` and `ρ ⪰ 0`, then `ρ` kills every `Vₓ w`. -/
lemma psd_sum_conj_ker {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) {Y : Type*} [Fintype Y]
    (V : Y → Matrix m n ℂ) {w : n → ℂ} (h : (∑ y, (V y)ᴴ * ρ * V y) *ᵥ w = 0) (y : Y) :
    ρ *ᵥ (V y *ᵥ w) = 0 := by
  have h0 : ∑ y, star (V y *ᵥ w) ⬝ᵥ (ρ *ᵥ (V y *ᵥ w)) = 0 := by
    have : star w ⬝ᵥ ((∑ y, (V y)ᴴ * ρ * V y) *ᵥ w) = 0 := by rw [h, dotProduct_zero]
    rw [sum_mulVec, dotProduct_sum] at this
    simpa only [dotProduct_conj_mulVec] using this
  have hn : ∀ y, 0 ≤ star (V y *ᵥ w) ⬝ᵥ (ρ *ᵥ (V y *ᵥ w)) := fun y =>
    hρ.dotProduct_mulVec_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hn y).1 h0 y (Finset.mem_univ _)
  exact (hρ.dotProduct_mulVec_zero_iff _).1 this

lemma embA_mulVec (a : ιA) (w : ιB → ℂ) :
    embA (ιB := ιB) a *ᵥ w = kronVec (Pi.single a 1) w := by
  ext ⟨a', b⟩
  simp only [mulVec, dotProduct, embA, of_apply, kronVec, Prod.mk.injEq]
  by_cases h : a' = a
  · subst h; simp
  · simp [h]

lemma embB_mulVec (b : ιB) (v : ιA → ℂ) :
    embB (ιA := ιA) b *ᵥ v = kronVec v (Pi.single b 1) := by
  ext ⟨a, b'⟩
  simp only [mulVec, dotProduct, embB, of_apply, kronVec, Prod.mk.injEq]
  by_cases h : b' = b
  · subst h; simp
  · simp [h]

lemma kronVec_eq_sum_left (e : ιA → ℂ) (w : ιB → ℂ) :
    kronVec e w = ∑ a, e a • kronVec (Pi.single a 1) w := by
  ext ⟨a', b⟩
  simp [kronVec, Finset.sum_apply, Pi.single_apply]

lemma kronVec_eq_sum_right (v : ιA → ℂ) (e : ιB → ℂ) :
    kronVec v e = ∑ b, e b • kronVec v (Pi.single b 1) := by
  ext ⟨a, b'⟩
  simp [kronVec, Finset.sum_apply, Pi.single_apply, mul_comm]

/-- A positive semidefinite `ρ^{AB}` kills `e ⊗ w` whenever `ρ^B` kills `w`. -/
lemma ker_kron_of_traceA {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hρ : ρ.PosSemidef) {w : ιB → ℂ}
    (hw : traceA ρ *ᵥ w = 0) (e : ιA → ℂ) : ρ *ᵥ kronVec e w = 0 := by
  have h1 : ∀ a, ρ *ᵥ kronVec (Pi.single a 1) w = 0 := fun a => by
    rw [← embA_mulVec]
    exact psd_sum_conj_ker hρ (fun a => embA a) (by rw [← traceA_eq_sum]; exact hw) a
  rw [kronVec_eq_sum_left, mulVec_sum]
  simp [mulVec_smul, h1]

/-- A positive semidefinite `ρ^{AB}` kills `v ⊗ e` whenever `ρ^A` kills `v`. -/
lemma ker_kron_of_traceB {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hρ : ρ.PosSemidef) {v : ιA → ℂ}
    (hv : traceB ρ *ᵥ v = 0) (e : ιB → ℂ) : ρ *ᵥ kronVec v e = 0 := by
  have h1 : ∀ b, ρ *ᵥ kronVec v (Pi.single b 1) = 0 := fun b => by
    rw [← embB_mulVec]
    exact psd_sum_conj_ker hρ (fun b => embB b) (by rw [← traceB_eq_sum]; exact hv) b
  rw [kronVec_eq_sum_right, mulVec_sum]
  simp [mulVec_smul, h1]

/-- `supp ρ^{AB} ⊆ supp(σ ⊗ τ)` implies `supp ρ^A ⊆ supp σ`. -/
lemma suppLE_traceB_of_kron {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {σ : Matrix ιA ιA ℂ}
    {τ : Matrix ιB ιB ℂ} (h : SuppLE ρ (σ ⊗ₖ τ)) : SuppLE (traceB ρ) σ := by
  intro v hv
  rw [traceB_eq_sum, sum_mulVec]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, embB_mulVec,
    h _ (by rw [kronecker_mulVec_kronVec, hv]; ext; simp [kronVec]), mulVec_zero]

/-- `supp ρ^{AB} ⊆ supp(σ ⊗ τ)` implies `supp ρ^B ⊆ supp τ`. -/
lemma suppLE_traceA_of_kron {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {σ : Matrix ιA ιA ℂ}
    {τ : Matrix ιB ιB ℂ} (h : SuppLE ρ (σ ⊗ₖ τ)) : SuppLE (traceA ρ) τ := by
  intro w hw
  rw [traceA_eq_sum, sum_mulVec]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, embA_mulVec,
    h _ (by rw [kronecker_mulVec_kronVec, hw]; ext; simp [kronVec]), mulVec_zero]

/-- Conversely, `supp ρ^A ⊆ supp σ` and `supp ρ^B ⊆ supp τ` give `supp ρ ⊆ supp(σ ⊗ τ)`. -/
lemma suppLE_kron {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {σ : Matrix ιA ιA ℂ}
    {τ : Matrix ιB ιB ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) (hτ : τ.IsHermitian)
    (h1 : SuppLE (traceB ρ) σ) (h2 : SuppLE (traceA ρ) τ) : SuppLE ρ (σ ⊗ₖ τ) := by
  intro w hw
  set E := eigenONB hσ
  set F := eigenONB hτ
  set G := E.kron F
  rw [G.expand w, mulVec_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mulVec_smul]
  by_cases hc0 : star (G.vec p) ⬝ᵥ w = 0
  · rw [hc0, zero_smul]
  have hv : E.val p.1 * F.val p.2 = 0 := by
    have := congrArg (fun u => star (G.vec p) ⬝ᵥ u) hw
    simp only [dotProduct_zero] at this
    rw [herm_dotProduct_mulVec_comm (isHermitian_kronecker hσ hτ), G.eigen, star_smul,
      smul_dotProduct, smul_eq_zero] at this
    rcases this with h | h
    · have h' : ((G.val p : ℝ) : ℂ) = 0 := by simpa using h
      exact_mod_cast h'
    · exact absurd h hc0
  change (star (G.vec p) ⬝ᵥ w) • (ρ *ᵥ kronVec (E.vec p.1) (F.vec p.2)) = 0
  rcases mul_eq_zero.1 hv with h | h
  · rw [ker_kron_of_traceB hρ (h1 _ (by rw [E.eigen, h]; simp)), smul_zero]
  · rw [ker_kron_of_traceA hρ (h2 _ (by rw [F.eigen, h]; simp)), smul_zero]

lemma kronVec_zero_right (u : ιA → ℂ) : kronVec u (0 : ιB → ℂ) = 0 := by
  ext; simp [kronVec]

lemma kronVec_zero_left (v : ιB → ℂ) : kronVec (0 : ιA → ℂ) v = 0 := by
  ext; simp [kronVec]

/-- `ρ^{AB} (1 ⊗ supp τ) = ρ^{AB}` when `supp ρ^B ⊆ supp τ`. -/
lemma mul_one_kronecker_suppProj {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {τ : Matrix ιB ιB ℂ}
    (hρ : ρ.PosSemidef) (hτ : τ.IsHermitian) (h : SuppLE (traceA ρ) τ) :
    ρ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ suppProj τ) = ρ := by
  set E := eigenONB (isHermitian_one (n := ιA) (α := ℂ))
  set F := eigenONB hτ
  refine (E.kron F).ext_mulVec fun p => ?_
  rw [← mulVec_mulVec]
  change ρ *ᵥ (((1 : Matrix ιA ιA ℂ) ⊗ₖ suppProj τ) *ᵥ kronVec (E.vec p.1) (F.vec p.2)) =
    ρ *ᵥ kronVec (E.vec p.1) (F.vec p.2)
  rw [kronecker_mulVec_kronVec, one_mulVec, suppProj, F.cfc_mulVec hτ]
  by_cases hq : F.val p.2 = 0
  · rw [ker_kron_of_traceA hρ (h (F.vec p.2) (by rw [F.eigen, hq]; simp))]
    simp only [hq, ↓reduceIte, Complex.ofReal_zero, zero_smul, kronVec_zero_right,
      mulVec_zero]
  · simp only [hq, ↓reduceIte, Complex.ofReal_one, one_smul]

/-- `ρ^{AB} (supp σ ⊗ 1) = ρ^{AB}` when `supp ρ^A ⊆ supp σ`. -/
lemma mul_suppProj_kronecker_one {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {σ : Matrix ιA ιA ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) (h : SuppLE (traceB ρ) σ) :
    ρ * (suppProj σ ⊗ₖ (1 : Matrix ιB ιB ℂ)) = ρ := by
  set E := eigenONB hσ
  set F := eigenONB (isHermitian_one (n := ιB) (α := ℂ))
  refine (E.kron F).ext_mulVec fun p => ?_
  rw [← mulVec_mulVec]
  change ρ *ᵥ ((suppProj σ ⊗ₖ (1 : Matrix ιB ιB ℂ)) *ᵥ kronVec (E.vec p.1) (F.vec p.2)) =
    ρ *ᵥ kronVec (E.vec p.1) (F.vec p.2)
  rw [kronecker_mulVec_kronVec, one_mulVec, suppProj, E.cfc_mulVec hσ]
  by_cases hq : E.val p.1 = 0
  · rw [ker_kron_of_traceB hρ (h (E.vec p.1) (by rw [E.eigen, hq]; simp))]
    simp only [hq, ↓reduceIte, Complex.ofReal_zero, zero_smul, kronVec_zero_left,
      mulVec_zero]
  · simp only [hq, ↓reduceIte, Complex.ofReal_one, one_smul]

lemma trace_mul_kronecker_suppProj {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {τ : Matrix ιB ιB ℂ}
    (hρ : ρ.PosSemidef) (hτ : τ.IsHermitian) (h : SuppLE (traceA ρ) τ) (M : Matrix ιA ιA ℂ) :
    (ρ * (M ⊗ₖ suppProj τ)).trace = (traceB ρ * M).trace := by
  have : M ⊗ₖ suppProj τ = ((1 : Matrix ιA ιA ℂ) ⊗ₖ suppProj τ) * (M ⊗ₖ (1 : Matrix ιB ιB ℂ)) :=
    by rw [← mul_kronecker_mul, one_mul, mul_one]
  rw [this, ← mul_assoc, mul_one_kronecker_suppProj hρ hτ h, Matrix.trace_mul_comm ρ,
    trace_kronecker_one_mul, Matrix.trace_mul_comm M]

lemma trace_mul_suppProj_kronecker {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {σ : Matrix ιA ιA ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) (h : SuppLE (traceB ρ) σ) (M : Matrix ιB ιB ℂ) :
    (ρ * (suppProj σ ⊗ₖ M)).trace = (traceA ρ * M).trace := by
  have : suppProj σ ⊗ₖ M = (suppProj σ ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ((1 : Matrix ιA ιA ℂ) ⊗ₖ M) :=
    by rw [← mul_kronecker_mul, one_mul, mul_one]
  rw [this, ← mul_assoc, mul_suppProj_kronecker_one hρ hσ h, Matrix.trace_mul_comm ρ,
    trace_one_kronecker_mul, Matrix.trace_mul_comm M]

/-- `Tr(ρ^{AB} log(σ ⊗ τ)) = Tr(ρ^A log σ) + Tr(ρ^B log τ)` under the support conditions. -/
theorem trace_mul_logM_kronecker {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {σ : Matrix ιA ιA ℂ}
    {τ : Matrix ιB ιB ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) (hτ : τ.IsHermitian)
    (h1 : SuppLE (traceB ρ) σ) (h2 : SuppLE (traceA ρ) τ) :
    (ρ * logM (σ ⊗ₖ τ)).trace = (traceB ρ * logM σ).trace + (traceA ρ * logM τ).trace := by
  rw [logM_kronecker hσ hτ, mul_add, trace_add, trace_mul_kronecker_suppProj hρ hτ h2,
    trace_mul_suppProj_kronecker hρ hσ h1]

end Bipartite

end MIPStar.QInfo
