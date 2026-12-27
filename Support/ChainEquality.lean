import Support.ChainExtension

/-! Right multiplication by the adjoint of the second word preserves
the signed equality loss exactly. -/
noncomputable section
namespace Chain
open MIPStar.Connes.AltPort Gadget Finset
variable {E L : Type} {d : ℕ}

def equalityLoss (a : Word.Equality L) (u : L → UnitaryMatrix d) :=
  (Sec7.matrixTrace (Fin d)).Q
    (Word.eval 1 (mat u) a.lhs - twist a.neg (Word.eval 1 (mat u) a.rhs))

theorem corner (u : L → UnitaryMatrix d) : Word.InCorner 1 (mat u) :=
  ⟨one_mul _, star_one _, fun l => Word.Corner.of_unitary (isU_val (u l))⟩

variable (q : E → Word.Equality L)
local notation "Q" => Word.Equality.toWord q

theorem equality_word (e : E) (u : L → UnitaryMatrix d) :
    wordLoss (Q e) u = equalityLoss (q e) u := by
  have hu := Word.unitary (u := mat u) (fun l => isU_val (u l)) (q e).rhs
  unfold wordLoss equalityLoss
  rw [← (Sec7.matrixTrace (Fin d)).un_right (toUn hu) (wordResidual (Q e) u)]
  unfold wordResidual Word.Equality.toWord
  simp only [(corner u).append, (corner u).reversed, sub_mul, mul_assoc, hu.left,
    mul_one, twist_mul, one_mul]

theorem equality_solves (u : L → UnitaryMatrix d) (h : Word.Equality.Valid q 1 (mat u)) :
    Solves (Word.split Q) 1 (mat (extend Q u)) :=
  solves Q u (fun e => ((corner u).iff_equal _ _ _).mpr (h e))

theorem equality_length (e : E) :
    (Q e).letters.length = (q e).lhs.length + (q e).rhs.length := by
  simp [Word.Equality.toWord]

variable (μ : E → ℝ) [Fintype E]

theorem equality_bound (hμ : ∀ e, 0 ≤ μ e) (m : ℕ)
    (hm : ∀ e, (q e).lhs.length + (q e).rhs.length ≤ m)
    (u : Word.Label Q → UnitaryMatrix d) :
    (∑ e, μ e * equalityLoss (q e) (original Q u)) ≤
      ((m : ℝ) + 1)^2 * ∑ i, sample Q μ i * loss (Word.split Q i) u := by
  have h := bound Q μ hμ m (fun e => (equality_length q e).trans_le (hm e)) u
  simpa only [equality_word] using h

theorem equality_extend (u : L → UnitaryMatrix d) :
    (∑ i, sample Q μ i * loss (Word.split Q i) (extend Q u)) =
      ∑ e, μ e / count Q e * equalityLoss (q e) u := by
  rw [extend_cost]
  simp only [equality_word]

end Chain
