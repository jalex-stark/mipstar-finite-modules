import Support.ChainSampler

/-!
# Error budget for one split word

Read the private suffix labels from right to left. Multiplication by
each original letter preserves the norm exactly, so every letter costs
its own binary residual. Cauchy-Schwarz is applied only once, after the
final sign check.
-/
noncomputable section
namespace Chain
open MIPStar.Connes.AltPort Gadget Finset

variable {E L : Type} {d : ℕ}

def mat (u : L → UnitaryMatrix d) (l : L) : CMatrix d := (u l).val

def residual (q : Equation L) (u : L → UnitaryMatrix d) : CMatrix d :=
  q.x.eval 1 (mat u) * q.y.eval 1 (mat u) - twist q.neg (q.z.eval 1 (mat u))

def wordResidual (w : Word L) (u : L → UnitaryMatrix d) : CMatrix d :=
  Word.eval 1 (mat u) w.letters - twist w.neg 1

def wordLoss (w : Word L) (u : L → UnitaryMatrix d) :=
  (Sec7.matrixTrace (Fin d)).Q (wordResidual w u)

theorem loss_eq (q : Equation L) (u : L → UnitaryMatrix d) :
    rectHSNorm d (residual q u) ^ 2 = loss q u := Slice.normalized _

theorem wordLoss_eq (w : Word L) (u : L → UnitaryMatrix d) :
    rectHSNorm d (wordResidual w u) ^ 2 = wordLoss w u := Slice.normalized _

theorem tri (X Y Z : CMatrix d) :
    rectHSNorm d (X - Z) ≤ rectHSNorm d (X - Y) + rectHSNorm d (Y - Z) := by
  simpa only [sub_add_sub_cancel] using rectHSNorm_add_le d (X - Y) (Y - Z)

theorem signed_swap (n : Bool) (X Y : CMatrix d) :
    rectHSNorm d (X - twist n Y) = rectHSNorm d (Y - twist n X) := by
  cases n
  · exact rectHSNorm_sub_comm d X Y
  · simp [twist, add_comm]

theorem unit_left {A : CMatrix d} (h : IsU A) (X Y : CMatrix d) :
    rectHSNorm d (A * X - A * Y) = rectHSNorm d (X - Y) := by
  rw [← Matrix.mul_sub]
  exact rectHSNorm_unitary_mul d ⟨A, h.left, h.right⟩ _

variable (q : E → Word L) (u : Word.Label q → UnitaryMatrix d)

def original (l : L) := u (.inl l)

def actual (e : E) (i : ℕ) :=
  Word.eval 1 (mat (original q u)) ((q e).letters.drop i)

def claimed (e : E) (i : ℕ) :=
  (Word.site q e i).eval 1 (mat u)

def suffix (e : E) (i : ℕ) := rectHSNorm d (actual q u e i - claimed q u e i)

def binary (j : Word.Index q) := rectHSNorm d (residual (Word.split q j) u)

theorem end_suffix (e : E) : suffix q u e (q e).letters.length = 0 := by
  simp [suffix, actual, claimed, Word.site, Word.eval, Term.eval]

theorem step (e : E) (i : Fin (q e).letters.length) :
    suffix q u e i.val - suffix q u e (i.val + 1) ≤ binary q u (.inr ⟨e,i⟩) := by
  let X := (q e).letters[i.val].eval 1 (mat (original q u))
  have hx : IsU X := isU_atom _ _
  have ha : actual q u e i.val = X * actual q u e (i.val+1) := by
    unfold actual
    rw [List.drop_eq_getElem_cons i.isLt, Word.eval]
  have he : residual (Word.split q (.inr ⟨e,i⟩)) u =
      X * claimed q u e (i.val+1) - claimed q u e i.val := by
    change (Word.old q (q e).letters[i.val]).eval 1 (mat u) * _ - _ = _
    rw [Word.eval_old]
    rfl
  rw [binary, he, suffix, ha, sub_le_iff_le_add, add_comm (rectHSNorm d _)]
  refine (tri _ (X * claimed q u e (i.val+1)) _).trans ?_
  rw [unit_left hx, suffix]

theorem final_check (e : E) :
    rectHSNorm d (claimed q u e 0 - twist (q e).neg 1) = binary q u (.inl e) := by
  rw [signed_swap]
  change _ = rectHSNorm d ((1 : CMatrix d) * 1 - twist (q e).neg (claimed q u e 0))
  rw [mul_one]

theorem telescope (e : E) : rectHSNorm d (wordResidual (q e) (original q u)) ≤
    rowSum q (binary q u) e := by
  have h := sum_le_sum (s := univ) (fun i _ => step q u e i)
  have g (n : ℕ) (f : ℕ → ℝ) : (∑ i : Fin n, (f i.val - f (i.val+1))) = f 0 - f n := by
    rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' f n]
    exact sum_congr rfl fun i hi => dif_pos (mem_range.mp hi)
  rw [g, end_suffix, sub_zero] at h
  refine (tri _ (claimed q u e 0) _).trans ?_
  rw [final_check, rowSum, add_comm]
  refine add_le_add le_rfl ?_
  simpa only [suffix, actual, List.drop_zero] using h

end Chain
