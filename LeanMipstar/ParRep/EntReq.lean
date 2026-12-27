import LeanMipstar.ParRep.Anchor

/-!
# The paper's entanglement requirement

BVY (`scratch/refs/bvy/anchoring-arxiv.tex`, definition at line 524) define `𝓔(G, p)` as the
least `d` such that some quantum strategy on `ℂ^d ⊗ ℂ^d` wins with probability at least `p`.
The project's `Game.entReq` instead asks both local dimensions to be *at most* `d`. We define the
paper's version, `Game.entReqSym`, and prove the two agree (`Game.entReqSym_eq_entReq`) whenever
both answer sets are nonempty: a strategy of smaller local dimensions is padded by a direct sum
with an unused block on which the provers answer a fixed answer.
-/

open scoped Kronecker ComplexOrder
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MIPStar

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Expectations under conjugation: `⟨Jv, M Jv⟩ = ⟨v, J† M J v⟩`. -/
theorem star_mulVec_dotProduct_conj {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n n ℂ) (J : Matrix n m ℂ) (v : m → ℂ) :
    star (J *ᵥ v) ⬝ᵥ (M *ᵥ (J *ᵥ v)) = star v ⬝ᵥ ((Jᴴ * M * J) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- The isometric embedding `ℂ^ι → ℂ^(ι ⊕ κ)`. -/
def padIso (ι κ : Type*) [Fintype ι] [DecidableEq ι] : Matrix (ι ⊕ κ) ι ℂ :=
  fromRows 1 0

theorem padIso_conj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (E : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) :
    (padIso ι κ)ᴴ * fromBlocks E 0 0 D * padIso ι κ = E := by
  rw [padIso, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp

theorem posSemidef_fromBlocks_diag {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Matrix ι ι ℂ} {D : Matrix κ κ ℂ} (hE : E.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks E 0 0 D).PosSemidef := by
  set_option linter.deprecated false in
  obtain ⟨M, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hE
  set_option linter.deprecated false in
  obtain ⟨N, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hD
  have : fromBlocks (Mᴴ * M) 0 0 (Nᴴ * N) =
      (fromBlocks M 0 0 N)ᴴ * fromBlocks M 0 0 N := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

/-- Pad a POVM on `ℂ^ι` to `ℂ^(ι ⊕ κ)`, answering `a₀` on the extra block. -/
noncomputable def POVM.pad [DecidableEq A] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : POVM A ι) (a₀ : A) : POVM A (ι ⊕ κ) where
  E a := fromBlocks (P.E a) 0 0 (if a = a₀ then 1 else 0)
  posSemidef a := posSemidef_fromBlocks_diag (P.posSemidef a)
    (by split_ifs; exacts [PosSemidef.one, PosSemidef.zero])
  sum_eq_one := by
    have h := P.sum_eq_one
    ext i j
    rw [Matrix.sum_apply]
    rcases i with i | i <;> rcases j with j | j
    · simp only [fromBlocks_apply₁₁]
      rw [← Matrix.sum_apply, h]
      simp [one_apply]
    · simp [fromBlocks_one]
    · simp [fromBlocks_one]
    · simp only [fromBlocks_apply₂₂, fromBlocks_one]
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by simp [hb]) (by simp)]
      simp [one_apply]

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Pad a strategy by direct sums with unused blocks `κA`, `κB`. -/
noncomputable def QStrategy.pad [DecidableEq A] [DecidableEq B] (S : QStrategy X Y A B ιA ιB)
    (κA κB : Type*) [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (a₀ : A) (b₀ : B) : QStrategy X Y A B (ιA ⊕ κA) (ιB ⊕ κB) where
  ψ := (padIso ιA κA ⊗ₖ padIso ιB κB) *ᵥ S.ψ
  norm_ψ := by
    have := star_mulVec_dotProduct_conj 1 (padIso ιA κA ⊗ₖ padIso ιB κB) S.ψ
    rw [one_mulVec] at this
    rw [this, conjTranspose_kronecker, Matrix.mul_one, ← mul_kronecker_mul]
    have hA := padIso_conj (κ := κA) (1 : Matrix ιA ιA ℂ) 1
    have hB := padIso_conj (κ := κB) (1 : Matrix ιB ιB ℂ) 1
    rw [fromBlocks_one, Matrix.mul_one] at hA hB
    rw [hA, hB, one_kronecker_one, one_mulVec, S.norm_ψ]
  alice x := (S.alice x).pad a₀
  bob y := (S.bob y).pad b₀

theorem QStrategy.corr_pad [DecidableEq A] [DecidableEq B] (S : QStrategy X Y A B ιA ιB)
    (κA κB : Type*) [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (a₀ : A) (b₀ : B) : (S.pad κA κB a₀ b₀).corr = S.corr := by
  funext x y a b
  simp only [corr, pad, POVM.pad]
  rw [star_mulVec_dotProduct_conj, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, padIso_conj, padIso_conj]

namespace Game

/-- The entanglement requirement as defined in BVY (line 524): the least `d` such that a strategy
on `ℂ^d ⊗ ℂ^d` wins with probability at least `p`, and `⊤` if there is none. -/
noncomputable def entReqSym (G : Game X Y A B) (p : ℝ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ S : QStrategy X Y A B (Fin d) (Fin d), p ≤ G.winProb S.corr), (d : ℕ∞)

/-- BVY's `𝓔(G, p)` (line 524) equals the project's `Game.entReq` when both answer sets are
nonempty. (If, say, `A` is empty there are no POVMs on a nonzero space and both sides are `⊤`
unless `X` is empty; we do not treat that degenerate case.) -/
theorem entReqSym_eq_entReq (G : Game X Y A B) [Nonempty A] [Nonempty B] (p : ℝ) :
    G.entReqSym p = G.entReq p := by
  classical
  have key : ∀ d : ℕ, (∃ S : QStrategy X Y A B (Fin d) (Fin d), p ≤ G.winProb S.corr) ↔
      ∃ v ∈ G.qWinSet d, p ≤ v := by
    intro d
    constructor
    · rintro ⟨S, hS⟩
      exact ⟨_, ⟨Fin d, Fin d, inferInstance, inferInstance, inferInstance, inferInstance, S,
        by simp, by simp, rfl⟩, hS⟩
    · rintro ⟨_, ⟨ιA, ιB, i1, i2, i3, i4, S, hA, hB, rfl⟩, hv⟩
      let T := S.pad (Fin (d - Fintype.card ιA)) (Fin (d - Fintype.card ιB))
        (Classical.arbitrary A) (Classical.arbitrary B)
      have eA : ιA ⊕ Fin (d - Fintype.card ιA) ≃ Fin d :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]; omega)
      have eB : ιB ⊕ Fin (d - Fintype.card ιB) ≃ Fin d :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]; omega)
      refine ⟨T.reindex eA eB, ?_⟩
      rwa [QStrategy.corr_reindex, QStrategy.corr_pad]
  simp only [entReqSym, entReq, key]

end Game

end MIPStar
