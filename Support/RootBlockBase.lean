import Support.YesReadBlock

/-! Rectangular block entries, with no commutativity assumption on the
coefficient ring. The three coordinate types may all be different. -/
noncomputable section
namespace RootBlock
variable {R N I J K L : Type} [Ring R] [DecidableEq N] [Fintype I] [Fintype J]
    [Fintype K] [Fintype L] (i : I ↪ N) (j : J ↪ N) (k : K ↪ N) (l : L ↪ N)

def place (X : Matrix I J R) : Matrix N N R :=
  ∑ a, ∑ b, Matrix.single (i a) (j b) (X a b)

lemma place_add (X Y : Matrix I J R) :
    place i j (X + Y) = place i j X + place i j Y := by
  simp only [place,Matrix.add_apply,Matrix.single_add,Finset.sum_add_distrib]

@[simp] lemma place_zero : place i j (0 : Matrix I J R) = 0 := by
  simp [place]

lemma place_single [DecidableEq I] [DecidableEq J] (a : I) (b : J) (r : R) :
    place i j (Matrix.single a b r) = Matrix.single (i a) (j b) r := by
  rw [place,Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Matrix.single_apply_same]
    · intro c _ h
      rw [Matrix.single_apply_of_col_ne _ _ h.symm,Matrix.single_zero]
    · simp
  · intro c _ h
    exact Finset.sum_eq_zero fun d _ => by
      rw [Matrix.single_apply_of_row_ne h.symm,Matrix.single_zero]
  · simp

variable [Fintype N]

lemma vanish (h : ∀ b c, j b ≠ k c) (X : Matrix I J R) (Y : Matrix K L R) :
    place i j X * place k l Y = 0 := by
  unfold place
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  exact Matrix.single_mul_single_of_ne _ _ _ _ (h _ _) _

lemma place_mul (X : Matrix I J R) (Y : Matrix J K R) :
    place i j X * place j k Y = place i k (X * Y) := by
  classical
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B a b => rw [place_add,add_mul,Matrix.add_mul,place_add,a,b]
  | h_std_basis a b x =>
    induction Y using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B c d => rw [place_add,mul_add,Matrix.mul_add,place_add,c,d]
    | h_std_basis c d y =>
      rw [place_single,place_single]
      by_cases e : b = c
      · subst c
        rw [Matrix.single_mul_single_same,Matrix.single_mul_single_same,place_single]
      · rw [Matrix.single_mul_single_of_ne _ _ _ _ (j.injective.ne e),
          Matrix.single_mul_single_of_ne _ _ _ _ e,place_zero]

end RootBlock
