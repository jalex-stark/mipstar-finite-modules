import LeanMipstar.QInfo.EntropySpectral

/-!
# Relative entropy, von Neumann entropy, mutual information (BVY, Section 4.1)

Definitions of BVY, "Anchored parallel repetition for nonlocal games", Section 4.1
(`scratch/refs/bvy/anchoring-arxiv.tex`, lines 906–912), and Klein's inequality
(`prop:relative_entropy_nonneg`).

## Modelling choices

* **Logarithm base.** The paper writes `2^λ` and `1/(2 ln 2)`, so its logarithm is base 2. The
  base is the single constant `entLogBase = 2`; every logarithm below is `Real.logb entLogBase`.
* **`0 log 0 = 0`.** `Real.log 0 = 0` in mathlib, so `logM A = cfc (Real.logb 2) A` is the
  logarithm on the support of `A` and `0` on its kernel, which is exactly the paper's convention
  (its proofs use `log ρ = ∑ log λᵢ |uᵢ⟩⟨uᵢ|` over the nonzero eigenvalues).
* **`+∞`.** `relEnt ρ σ : EReal` is `⊤` unless `supp ρ ⊆ supp σ`, i.e. `ker σ ⊆ ker ρ`
  (`SuppLE ρ σ`), and otherwise the real number `Tr ρ (log ρ - log σ)`. `EReal` (not `ℝ≥0∞`) is
  used because the relative entropy of unnormalised positive matrices can be negative, and it
  lets the chain rule be an equality with both sides possibly `⊤`, as in the paper.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The base of all logarithms in the entropy library: `2`, as in BVY (which writes `2^λ` and
`1/(2 ln 2)`). Change this one definition to convert statements to another base. -/
noncomputable def entLogBase : ℝ := 2

lemma one_lt_entLogBase : 1 < entLogBase := by norm_num [entLogBase]

lemma log_entLogBase_pos : 0 < Real.log entLogBase := Real.log_pos one_lt_entLogBase

/-- The matrix logarithm (base `entLogBase`), with the convention `log 0 = 0`: on a Hermitian
matrix it is `∑ᵢ logb λᵢ |uᵢ⟩⟨uᵢ|`, so on a positive semidefinite matrix it is the logarithm on
the support and `0` on the kernel. -/
noncomputable def logM (A : Matrix n n ℂ) : Matrix n n ℂ := cfc (Real.logb entLogBase) A

/-- `supp(X)`, the projection onto the image of a Hermitian matrix `X` (BVY line 908). -/
noncomputable def suppProj (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) A

/-- Support inclusion `supp ρ ⊆ supp σ`, stated as `ker σ ⊆ ker ρ` (equivalent for Hermitian
matrices, and needs no projections). -/
def SuppLE (ρ σ : Matrix n n ℂ) : Prop := ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- The finite part `Tr(ρ (log ρ - log σ))` of the relative entropy (real part; it is real for
Hermitian `ρ`, `σ`). -/
noncomputable def relEntReal (ρ σ : Matrix n n ℂ) : ℝ := (ρ * (logM ρ - logM σ)).trace.re

open Classical in
/-- **Relative entropy** `D(ρ‖σ) = Tr(ρ (log ρ - log σ))` (BVY line 908), `+∞` when the support
of `ρ` is not contained in the support of `σ`. -/
noncomputable def relEnt (ρ σ : Matrix n n ℂ) : EReal :=
  if SuppLE ρ σ then (relEntReal ρ σ : EReal) else ⊤

/-- **Von Neumann entropy** `S(ρ) = -Tr(ρ log ρ)`. -/
noncomputable def vnEntropy (ρ : Matrix n n ℂ) : ℝ := -(ρ * logM ρ).trace.re

/-- **Relative min-entropy** `D_∞(ρ‖σ) = min {λ : ρ ⪯ 2^λ σ}` (BVY line 908), `+∞` if the set
is empty. Written as an infimum in `EReal` (the infimum of the empty set is `⊤`). -/
noncomputable def relMinEnt (ρ σ : Matrix n n ℂ) : EReal :=
  sInf {x : EReal | ∃ l : ℝ, x = l ∧ (((entLogBase ^ l : ℝ) : ℂ) • σ - ρ).PosSemidef}

section Bipartite

variable {ιA ιB ιC : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- **Mutual information** `I(A:B)_ρ = D(ρ^{AB} ‖ ρ^A ⊗ ρ^B)` (BVY line 908). -/
noncomputable def mutualInfo (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : EReal :=
  relEnt ρ (traceB ρ ⊗ₖ traceA ρ)

/-- Partial trace over the middle factor of `A ⊗ (B ⊗ C)`, giving `ρ^{AC}`. -/
noncomputable def traceMid (ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ) :
    Matrix (ιA × ιC) (ιA × ιC) ℂ :=
  Matrix.of fun i j => ∑ b, ρ (i.1, (b, i.2)) (j.1, (b, j.2))

/-- **Conditional mutual information** `I(A:B|C)_ρ = I(A:BC)_ρ - I(A:C)_ρ` (BVY line 908), for
`ρ` on `A ⊗ (B ⊗ C)`. -/
noncomputable def condMutualInfo (ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ) : EReal :=
  mutualInfo ρ - mutualInfo (traceMid ρ)

end Bipartite

/-! ### Spectral formula and Klein's inequality -/

section Klein

variable {k l : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

lemma EigenONB.val_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (E : EigenONB A k) (i : k) :
    0 ≤ E.val i := by
  have h := hA.dotProduct_mulVec_nonneg (E.vec i)
  rw [E.dotProduct_mulVec_self] at h
  exact Complex.zero_le_real.mp h

/-- `⟨u, A u⟩ = ∑ᵢ λᵢ |⟨uᵢ, u⟩|²`. -/
lemma EigenONB.re_dotProduct_mulVec {A : Matrix n n ℂ} (E : EigenONB A k) (u : n → ℂ) :
    (star u ⬝ᵥ (A *ᵥ u)).re = ∑ i, E.val i * Complex.normSq (star (E.vec i) ⬝ᵥ u) := by
  conv_lhs => rw [E.eq_sum, sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec', dotProduct_smul, dotProduct_smul,
    ← ONB.star_dotProduct_swap (E.vec i) u]
  simp only [smul_eq_mul]
  rw [Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma EigenONB.trace_re {A : Matrix n n ℂ} (E : EigenONB A k) :
    A.trace.re = ∑ i, E.val i := by
  rw [E.trace_eq_sum, Complex.re_sum]; simp

/-- Real parts of `Tr(ρ log σ)`, in an eigenbasis of `σ`. -/
lemma re_trace_mul_logM {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) (F : EigenONB σ l)
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    (ρ * logM σ).trace.re =
      ∑ j, Real.logb entLogBase (F.val j) * (star (F.vec j) ⬝ᵥ (ρ *ᵥ F.vec j)).re := by
  rw [logM, F.trace_mul_cfc hσ, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul]

/-- The finite part of the relative entropy in eigenbases `(uᵢ, pᵢ)` of `ρ`, `(wⱼ, qⱼ)` of `σ`. -/
lemma relEntReal_eq {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (E : EigenONB ρ k) (F : EigenONB σ l) :
    relEntReal ρ σ = ∑ i, E.val i * Real.logb entLogBase (E.val i) -
      ∑ j, Real.logb entLogBase (F.val j) * (star (F.vec j) ⬝ᵥ (ρ *ᵥ F.vec j)).re := by
  rw [relEntReal, mul_sub, trace_sub, Complex.sub_re, re_trace_mul_logM hρ E ρ hρ,
    re_trace_mul_logM hσ F ρ hρ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E.dotProduct_mulVec_self, Complex.ofReal_re, mul_comm]

/-- The scalar Klein inequality `p - q ≤ p log p - p log q`, weighted, with `log 0 = 0`. -/
lemma klein_scalar {P p q : ℝ} (hP : 0 ≤ P) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : q = 0 → P * p = 0) :
    P * (p - q) / Real.log entLogBase ≤
      P * (p * Real.logb entLogBase p - p * Real.logb entLogBase q) := by
  have hl := log_entLogBase_pos
  rw [div_le_iff₀ hl]
  simp only [Real.logb]
  have e : P * (p * (Real.log p / Real.log entLogBase) - p * (Real.log q / Real.log entLogBase))
      * Real.log entLogBase = P * (p * Real.log p - p * Real.log q) := by
    field_simp
  rw [e]
  rcases hq.eq_or_lt with hq0 | hq0
  · subst hq0
    have := h rfl
    simp only [Real.log_zero, mul_zero, sub_zero]
    rw [← mul_assoc, this]; simp
  rcases hp.eq_or_lt with hp0 | hp0
  · subst hp0; simp only [zero_sub, zero_mul, sub_self, mul_zero]; nlinarith
  apply mul_le_mul_of_nonneg_left _ hP
  have := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  rw [Real.log_div hq0.ne' hp0.ne'] at this
  have h2 : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) :=
    mul_le_mul_of_nonneg_left this hp
  have e2 : p * (q / p - 1) = q - p := by field_simp
  linarith

/-- **Klein's inequality**, general form: for positive semidefinite `ρ`, `σ` with
`supp ρ ⊆ supp σ`, `Tr(ρ (log ρ - log σ)) ≥ (Tr ρ - Tr σ) / ln 2`. -/
theorem relEntReal_ge {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsupp : SuppLE ρ σ) :
    (ρ.trace.re - σ.trace.re) / Real.log entLogBase ≤ relEntReal ρ σ := by
  set E := eigenONB hρ.1
  set F := eigenONB hσ.1
  set P : n → n → ℝ := fun i j => Complex.normSq (star (E.vec i) ⬝ᵥ F.vec j)
  have hP : ∀ i j, 0 ≤ P i j := fun i j => Complex.normSq_nonneg _
  have rowP : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have := F.sum_normSq (E.vec i)
    rw [E.orth_self] at this
    simp only [Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P]
    rw [← Complex.normSq_conj, ← Complex.star_def, ONB.star_dotProduct_swap]
  have colP : ∀ j, ∑ i, P i j = 1 := by
    intro j
    have := E.sum_normSq (F.vec j)
    rw [F.orth_self] at this
    simpa using this
  have hrho : ∀ j, (star (F.vec j) ⬝ᵥ (ρ *ᵥ F.vec j)).re = ∑ i, E.val i * P i j :=
    fun j => E.re_dotProduct_mulVec _
  have hp : ∀ i, 0 ≤ E.val i := E.val_nonneg hρ
  have hq : ∀ j, 0 ≤ F.val j := F.val_nonneg hσ
  have hzero : ∀ i j, F.val j = 0 → P i j * E.val i = 0 := by
    intro i j hj
    have h1 : σ *ᵥ F.vec j = 0 := by rw [F.eigen, hj]; simp
    have h2 := hsupp _ h1
    have h3 : ∑ i, E.val i * P i j = 0 := by rw [← hrho, h2]; simp
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hP i j))] at h3
    rw [mul_comm]; exact h3 i (Finset.mem_univ _)
  rw [relEntReal_eq hρ.1 hσ.1 E F, E.trace_re, F.trace_re]
  simp only [hrho]
  have lhs : (∑ i, E.val i - ∑ j, F.val j) =
      ∑ i, ∑ j, P i j * (E.val i - F.val j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, rowP, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, colP, one_mul]
  have rhs : ∑ i, E.val i * Real.logb entLogBase (E.val i) -
      ∑ j, Real.logb entLogBase (F.val j) * ∑ i, E.val i * P i j =
      ∑ i, ∑ j, P i j * (E.val i * Real.logb entLogBase (E.val i) -
        E.val i * Real.logb entLogBase (F.val j)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, rowP, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  rw [lhs, rhs, Finset.sum_div]
  simp only [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact klein_scalar (hP i j) (hp i) (hq j) (hzero i j)

/-- **`prop:relative_entropy_nonneg`** (BVY line 913; Klein's inequality): the relative entropy
of two density matrices is nonnegative. -/
theorem relEnt_nonneg {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    0 ≤ relEnt ρ σ := by
  unfold relEnt
  split_ifs with h
  · have := relEntReal_ge hρ.1 hσ.1 h
    rw [hρ.2, hσ.2, sub_self, zero_div] at this
    exact EReal.coe_nonneg.mpr this
  · exact le_top

end Klein

end MIPStar.QInfo
