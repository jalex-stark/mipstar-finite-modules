import LeanMipstar.Game.Basic

/-!
# Schmidt rank and the entanglement requirement

The paper (Ji–Natarajan–Vidick–Wright–Yuen, `\label{def:ent}`) defines `𝓔(G, ν)` as the least
Schmidt rank of the state of a finite-dimensional strategy winning with probability at least `ν`.
`Game.entReq` (in `Game/Defs.lean`) instead bounds both local dimensions. We define the Schmidt
rank, the paper's quantity `Game.entReqSchmidt`, and prove `Game.entReqSchmidt_eq_entReq`.

The nontrivial direction compresses a strategy onto the supports of the reduced states: with
isometries `V_A`, `V_B` onto the column spaces of the coefficient matrix `Ψ` of `ψ` and of `Ψᵀ`,
the state `φ = (V_Aᴴ ⊗ V_Bᴴ) ψ` and the POVMs `V_Aᴴ E V_A`, `V_Bᴴ F V_B` have the same
correlation, and local dimensions equal to the Schmidt rank.
-/

open scoped Kronecker ComplexOrder InnerProductSpace
open Matrix

namespace MIPStar

section Matrices

variable {m n p q p' q' : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [Fintype p'] [Fintype q']

/-- Conjugating a product operator by product maps:
`⟨(V⊗W)φ, (X⊗Y)(V'⊗W')φ'⟩ = ⟨φ, (VᴴXV' ⊗ WᴴYW')φ'⟩`. -/
theorem star_kron_dotProduct (V : Matrix m p ℂ) (W : Matrix n q ℂ) (V' : Matrix m p' ℂ)
    (W' : Matrix n q' ℂ) (X : Matrix m m ℂ) (Y : Matrix n n ℂ) (φ : p × q → ℂ)
    (φ' : p' × q' → ℂ) :
    star ((V ⊗ₖ W) *ᵥ φ) ⬝ᵥ ((X ⊗ₖ Y) *ᵥ ((V' ⊗ₖ W') *ᵥ φ')) =
      star φ ⬝ᵥ (((Vᴴ * X * V') ⊗ₖ (Wᴴ * Y * W')) *ᵥ φ') := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    mul_kronecker_mul, mul_kronecker_mul]

omit [Fintype m] [Fintype n] in
/-- The coefficient matrix of `(V ⊗ W) φ` is `V Φ Wᵀ`. -/
theorem of_kron_mulVec (V : Matrix m p ℂ) (W : Matrix n q ℂ) (φ : p × q → ℂ) :
    Matrix.of (fun i j => ((V ⊗ₖ W) *ᵥ φ) (i, j)) =
      V * Matrix.of (fun k l => φ (k, l)) * Wᵀ := by
  ext i j
  simp only [of_apply, mulVec, dotProduct, kroneckerMap_apply, mul_apply, transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

omit [Fintype m] in
/-- Subadditivity of the rank of complex matrices. -/
theorem rank_add_le' (M N : Matrix m n ℂ) : (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- An isometry onto the column space: for every `M` there is `V : m × Fin (rank M)` with
`VᴴV = 1` and `VVᴴM = M`. -/
theorem exists_isometry_range (M : Matrix m n ℂ) :
    ∃ (r : ℕ) (V : Matrix m (Fin r) ℂ), r = M.rank ∧ Vᴴ * V = 1 ∧ V * Vᴴ * M = M := by
  set S : Submodule ℂ (m → ℂ) := Submodule.span ℂ (Set.range M.col) with hS
  set W : Submodule ℂ (EuclideanSpace ℂ m) :=
    S.map ((WithLp.linearEquiv 2 ℂ (m → ℂ)).symm.toLinearMap :
      (m → ℂ) →ₗ[ℂ] EuclideanSpace ℂ m)
  have hW : Module.finrank ℂ W = M.rank := by
    rw [rank_eq_finrank_span_cols, LinearEquiv.finrank_map_eq]
  let b := stdOrthonormalBasis ℂ W
  refine ⟨_, fun i k => (b k : EuclideanSpace ℂ m) i, hW, ?_, ?_⟩
  · ext k l
    have h := orthonormal_iff_ite.mp b.orthonormal k l
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [mul_apply, conjTranspose_apply, one_apply]
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  · ext i j
    have hmem : WithLp.toLp 2 (M.col j) ∈ W :=
      ⟨M.col j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
    have h := b.sum_repr' ⟨_, hmem⟩
    have h2 := congrArg (fun v : W => (v : EuclideanSpace ℂ m) i) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct] at h2
    rw [show M i j = M.col j i from rfl, ← h2]
    simp only [mul_apply, conjTranspose_apply, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Finset.sum_apply, col_apply, mul_comm, mul_left_comm, Finset.mul_sum]

end Matrices

/-- The Schmidt rank of `ψ ∈ ℂ^ιA ⊗ ℂ^ιB`: the rank of its coefficient matrix `Ψ i j = ψ (i, j)`.
This equals the least number of terms in a Schmidt decomposition (the paper's definition just
before `\label{def:ent}`), by the singular value decomposition. -/
noncomputable def schmidtRank {ιA ιB : Type*} [Fintype ιB] (ψ : ιA × ιB → ℂ) : ℕ :=
  (Matrix.of fun i j => ψ (i, j)).rank

/-- The Schmidt rank is at most the first local dimension. -/
theorem schmidtRank_le_card_left {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    (ψ : ιA × ιB → ℂ) : schmidtRank ψ ≤ Fintype.card ιA :=
  rank_le_card_height _

/-- The Schmidt rank is at most the second local dimension. -/
theorem schmidtRank_le_card_right {ιA ιB : Type*} [Fintype ιB] (ψ : ιA × ιB → ℂ) :
    schmidtRank ψ ≤ Fintype.card ιB :=
  rank_le_card_width _

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Compress a POVM by an isometry `V` (`VᴴV = 1`): the elements `Vᴴ E V`. -/
noncomputable def POVM.compress {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (P : POVM A ι) (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1) : POVM A κ where
  E a := Vᴴ * P.E a * V
  posSemidef a := (P.posSemidef a).conjTranspose_mul_mul_same V
  sum_eq_one := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, P.sum_eq_one, Matrix.mul_one, hV]

/-- **Compression to the Schmidt rank.** Every strategy has a strategy with the same correlation
whose local dimensions both equal the Schmidt rank of its state. -/
theorem QStrategy.exists_compress {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (S : QStrategy X Y A B ιA ιB) :
    ∃ S' : QStrategy X Y A B (Fin (schmidtRank S.ψ)) (Fin (schmidtRank S.ψ)),
      S'.corr = S.corr := by
  set M : Matrix ιA ιB ℂ := Matrix.of fun i j => S.ψ (i, j) with hM
  obtain ⟨r, VA, hr, hVA, hPA⟩ := exists_isometry_range M
  obtain ⟨r', VB, hr', hVB, hPB⟩ := exists_isometry_range Mᵀ
  rw [rank_transpose] at hr'
  obtain rfl : r = r' := hr.trans hr'.symm
  rw [show schmidtRank S.ψ = r from hr.symm]
  set φ : Fin r × Fin r → ℂ := (VAᴴ ⊗ₖ VBᴴ) *ᵥ S.ψ
  have hMP : VA * VAᴴ * M * (VB * VBᴴ)ᵀ = M := by
    have : M * (VB * VBᴴ)ᵀ = M := by
      rw [← transpose_transpose M, ← transpose_mul, hPB]
    rw [Matrix.mul_assoc, this, hPA]
  have hψ : (VA ⊗ₖ VB) *ᵥ φ = S.ψ := by
    have h1 := of_kron_mulVec (VA * VAᴴ) (VB * VBᴴ) S.ψ
    rw [hMP] at h1
    funext ⟨i, j⟩
    have := congrFun (congrFun h1 i) j
    simp only [of_apply, hM] at this
    rw [mulVec_mulVec, ← mul_kronecker_mul, this]
  refine ⟨⟨φ, ?_, fun x => (S.alice x).compress VA hVA, fun y => (S.bob y).compress VB hVB⟩,
    ?_⟩
  · have h := star_kron_dotProduct VA VB VA VB 1 1 φ φ
    rw [hψ, one_kronecker_one, one_mulVec, S.norm_ψ, Matrix.mul_one, Matrix.mul_one, hVA,
      hVB, one_kronecker_one, one_mulVec] at h
    exact h.symm
  · funext x y a b
    simp only [QStrategy.corr, POVM.compress]
    rw [← star_kron_dotProduct, hψ]

namespace Game

/-- The paper's entanglement requirement `𝓔(G, ν)` (`\label{def:ent}`): the least `d` such that
a finite-dimensional strategy whose state has Schmidt rank at most `d` wins with probability at
least `ν`, and `⊤` if there is none. -/
noncomputable def entReqSchmidt (G : Game X Y A B) (p : ℝ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
    (_ : DecidableEq ιB) (S : QStrategy X Y A B ιA ιB),
    schmidtRank S.ψ ≤ d ∧ p ≤ G.winProb S.corr), (d : ℕ∞)

/-- The defining conditions of `entReq` and `entReqSchmidt` agree for every bound `d`. -/
theorem schmidt_iff_qWinSet (G : Game X Y A B) (p : ℝ) (d : ℕ) :
    (∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
      (_ : DecidableEq ιB) (S : QStrategy X Y A B ιA ιB),
      schmidtRank S.ψ ≤ d ∧ p ≤ G.winProb S.corr) ↔ ∃ v ∈ G.qWinSet d, p ≤ v := by
  constructor
  · rintro ⟨ιA, ιB, _, _, _, _, S, hd, hp⟩
    obtain ⟨S', hS'⟩ := S.exists_compress
    refine ⟨_, ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, S', ?_, ?_,
      rfl⟩, ?_⟩
    · simpa using hd
    · simpa using hd
    · rwa [hS']
  · rintro ⟨_, ⟨ιA, ιB, _, _, _, _, S, hA, -, rfl⟩, hp⟩
    exact ⟨ιA, ιB, _, _, _, _, S, (schmidtRank_le_card_left _).trans hA, hp⟩

/-- The paper's Schmidt-rank entanglement requirement equals `Game.entReq`. -/
theorem entReqSchmidt_eq_entReq (G : Game X Y A B) (p : ℝ) :
    G.entReqSchmidt p = G.entReq p := by
  unfold entReqSchmidt entReq
  simp_rw [schmidt_iff_qWinSet]

/-- `entReq` is monotone in the threshold. -/
theorem entReq_mono (G : Game X Y A B) {p p' : ℝ} (h : p ≤ p') : G.entReq p ≤ G.entReq p' := by
  unfold entReq
  exact iInf_mono fun d => iInf_mono' fun ⟨v, hv, hp⟩ => ⟨⟨v, hv, h.trans hp⟩, le_rfl⟩

/-- `entReqSchmidt` is monotone in the threshold. -/
theorem entReqSchmidt_mono (G : Game X Y A B) {p p' : ℝ} (h : p ≤ p') :
    G.entReqSchmidt p ≤ G.entReqSchmidt p' := by
  simp only [entReqSchmidt_eq_entReq]
  exact G.entReq_mono h

end Game

end MIPStar
