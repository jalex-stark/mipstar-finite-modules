import LeanMipstar.QInfo.EntropySSA

/-!
# Quantum Raz's lemma (BVY `lem:quantum_raz`, line 1018)

For a state `ρ` on `X₁ ⋯ Xₙ A` and product states `σ₁, …, σₙ, σ_A`,
`∑ᵢ I(Xᵢ : A)_ρ ≤ D(ρ ‖ σ₁ ⊗ ⋯ ⊗ σₙ ⊗ σ_A)`.

The paper assumes the registers `Xᵢ` classical in both states; the proof below does not need
this, so the theorem is stated for arbitrary (quantum) registers, which contains the paper's
statement as a special case. The registers all have the same index type `α` (the paper's use has
identical registers), and `X = X₁ ⋯ Xₙ` is indexed by `Fin n → α`.

Proof (by induction on `n`, splitting off `X₁`): by `relEnt_kronecker_eq`,
`D(ρ ‖ σ₁ ⊗ Σ) = I(X₁ : R)_ρ + D(ρ^{X₁} ‖ σ₁) + D(ρ^R ‖ Σ)` with `R = X₂ ⋯ Xₙ A`; the middle
term is `≥ 0`, `I(X₁ : R) ≥ I(X₁ : A)` by monotonicity (`mutualInfo_traceMid_le`, which rests on
`relEntropyMonotone`), and the last term is bounded by induction. This replaces the paper's
chain-rule / Gibbs / SSA argument by the same ingredients in a different order.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace MIPStar.QInfo

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The tensor product `σ₁ ⊗ ⋯ ⊗ σₙ` on `(ℂ^α)^{⊗ n}`, indexed by `Fin n → α`. -/
noncomputable def razKron {n : ℕ} (σ : Fin n → Matrix α α ℂ) :
    Matrix (Fin n → α) (Fin n → α) ℂ :=
  Matrix.of fun x y => ∏ i, σ i (x i) (y i)

/-- The reduced state `ρ^{Xᵢ A}` of a state on `X₁ ⋯ Xₙ A`: the partial trace over all registers
`Xⱼ` with `j ≠ i`. -/
noncomputable def razMarg {n : ℕ} (i : Fin n)
    (ρ : Matrix ((Fin n → α) × ι) ((Fin n → α) × ι) ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun p q =>
    ∑ x : Fin n → α, if x i = p.1 then ρ (x, p.2) (Function.update x i q.1, q.2) else 0

/-- Splitting off the first register: `X₁ ⋯ Xₙ₊₁ A ≃ X₁ ⊗ (X₂ ⋯ Xₙ₊₁ A)`. -/
def razSplit (α ι : Type) (n : ℕ) : (Fin (n + 1) → α) × ι ≃ α × ((Fin n → α) × ι) where
  toFun p := (p.1 0, (Fin.tail p.1, p.2))
  invFun q := (Fin.cons q.1 q.2.1, q.2.2)
  left_inv p := by simp
  right_inv q := by simp

lemma razSplit_symm_apply {n : ℕ} (a : α) (x : Fin n → α) (u : ι) :
    (razSplit α ι n).symm (a, (x, u)) = (Fin.cons a x, u) := rfl

lemma razSum_fin_succ {n : ℕ} (f : (Fin (n + 1) → α) → ℂ) :
    ∑ x, f x = ∑ a, ∑ x : Fin n → α, f (Fin.cons a x) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  rfl

lemma razKron_isHermitian {n : ℕ} {σ : Fin n → Matrix α α ℂ} (hσ : ∀ i, (σ i).IsHermitian) :
    (razKron σ).IsHermitian := by
  refine IsHermitian.ext fun x y => ?_
  simp only [razKron, of_apply, Complex.star_def, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [← Complex.star_def]; exact (hσ i).apply _ _

lemma razKron_zero (σ : Fin 0 → Matrix α α ℂ) : razKron σ = 1 := by
  ext x y
  rw [Subsingleton.elim x y]
  simp [razKron]

lemma reindex_razSplit_kron {n : ℕ} (σ : Fin (n + 1) → Matrix α α ℂ) (σA : Matrix ι ι ℂ) :
    reindex (razSplit α ι n) (razSplit α ι n) (razKron σ ⊗ₖ σA) =
      σ 0 ⊗ₖ (razKron (Fin.tail σ) ⊗ₖ σA) := by
  ext ⟨a, x, u⟩ ⟨b, y, v⟩
  simp only [reindex_apply, submatrix_apply, razSplit_symm_apply, kroneckerMap_apply, razKron,
    of_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail, mul_assoc]

lemma traceMid_razSplit {n : ℕ} (ρ : Matrix ((Fin (n + 1) → α) × ι) ((Fin (n + 1) → α) × ι) ℂ) :
    traceMid (reindex (razSplit α ι n) (razSplit α ι n) ρ) = razMarg 0 ρ := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [traceMid, razMarg, of_apply, reindex_apply, submatrix_apply, razSplit_symm_apply]
  rw [razSum_fin_succ]
  simp only [Fin.cons_zero, Fin.update_cons_zero]
  rw [Finset.sum_comm]
  simp

lemma traceA_razSplit {n : ℕ} (k : Fin n)
    (ρ : Matrix ((Fin (n + 1) → α) × ι) ((Fin (n + 1) → α) × ι) ℂ) :
    razMarg k (traceA (reindex (razSplit α ι n) (razSplit α ι n) ρ)) = razMarg k.succ ρ := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [razMarg, traceA_apply, of_apply, reindex_apply, submatrix_apply,
    razSplit_symm_apply]
  rw [razSum_fin_succ]
  simp only [Fin.cons_succ, ← Fin.cons_update]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **Quantum Raz's lemma** (BVY `lem:quantum_raz`, line 1018): for a state `ρ` on
`X₁ ⋯ Xₙ A` and states `σ₁, …, σₙ, σ_A`, `∑ᵢ I(Xᵢ : A)_ρ ≤ D(ρ ‖ σ₁ ⊗ ⋯ ⊗ σₙ ⊗ σ_A)`.
The registers need not be classical (the paper assumes they are). -/
theorem sum_mutualInfo_razMarg_le (n : ℕ)
    (ρ : Matrix ((Fin n → α) × ι) ((Fin n → α) × ι) ℂ) (σ : Fin n → Matrix α α ℂ)
    (σA : Matrix ι ι ℂ) (hρ : IsDensity ρ) (hσ : ∀ i, IsDensity (σ i)) (hσA : IsDensity σA) :
    ∑ i, mutualInfo (razMarg i ρ) ≤ relEnt ρ (razKron σ ⊗ₖ σA) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, razKron_zero]
    refine relEnt_nonneg hρ ⟨PosSemidef.one.kronecker hσA.1, ?_⟩
    rw [trace_kronecker, trace_one, hσA.2]
    simp
  | succ n ih =>
    set ρ' := reindex (razSplit α ι n) (razSplit α ι n) ρ with hρ'def
    have hρ' : IsDensity ρ' := isDensity_reindex _ hρ
    have hK : ∀ {m} (τ : Fin m → Matrix α α ℂ), (∀ i, IsDensity (τ i)) →
        (razKron τ ⊗ₖ σA).IsHermitian := fun τ hτ =>
      isHermitian_kronecker (razKron_isHermitian fun i => (hτ i).1.isHermitian)
        hσA.1.isHermitian
    rw [← relEnt_reindex (razSplit α ι n) hρ.1.isHermitian (hK σ hσ), reindex_razSplit_kron,
      relEnt_kronecker_eq hρ'.1 (hσ 0).1.isHermitian (hK (Fin.tail σ) fun k => hσ k.succ),
      Fin.sum_univ_succ]
    have h1 : mutualInfo (razMarg 0 ρ) ≤ mutualInfo ρ' := by
      rw [← traceMid_razSplit]; exact mutualInfo_traceMid_le hρ'
    have h2 : 0 ≤ relEnt (traceB ρ') (σ 0) := relEnt_nonneg (IsDensity.traceB hρ') (hσ 0)
    have h3 : ∑ k : Fin n, mutualInfo (razMarg k.succ ρ) ≤
        relEnt (traceA ρ') (razKron (Fin.tail σ) ⊗ₖ σA) := by
      simp_rw [← traceA_razSplit]
      exact ih _ _ (IsDensity.traceA hρ') (fun k => hσ k.succ)
    calc mutualInfo (razMarg 0 ρ) + ∑ k : Fin n, mutualInfo (razMarg k.succ ρ)
        = mutualInfo (razMarg 0 ρ) + 0 + ∑ k : Fin n, mutualInfo (razMarg k.succ ρ) := by
          rw [add_zero]
      _ ≤ _ := add_le_add (add_le_add h1 h2) h3

end MIPStar.QInfo
