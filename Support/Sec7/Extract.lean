import Support.Sec7.Selection
import Support.Sec7.Rounding

/-!
# Extracting one piece from assembled matrix signs

An input table gives two Boolean values at each atom for each test instance.
A piece-dependent instance choice gives two assembled signs. The hypothesis
is a bound on their squared matrix distance for every such choice. This file
recovers conditional error probabilities directly from atom traces, including
when some pieces have zero weight, and selects a single positive-weight piece.
-/

noncomputable section
open Finset

namespace Sec7.Extract

variable {A α I T : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype I]
    [DecidableEq I] (E : Resolution α A) (P : Resolution I A) (t : Tr A)
    (piece : α → I)

lemma trace_nonneg (a : α) : 0 ≤ t.τ (E.p a) := by
  simpa only [Tr.Q, (E.proj a).symm, (E.proj a).sq] using t.nn (E.p a)

/-- The weight of a piece really is the sum of the traces of its atoms.
Only the projection inclusion for the designated piece is required. -/
lemma piece_trace (hle : ∀ a, E.p a * P.p (piece a) = E.p a) (i : I) :
    (∑ a ∈ univ.filter (fun a => piece a = i), t.τ (E.p a)) = t.τ (P.p i) := by
  rw [sum_filter]
  calc
    _ = ∑ a, t.τ (E.p a * P.p i) := by
      refine sum_congr rfl fun a _ => ?_
      by_cases h : piece a = i
      · rw [if_pos h, ← h, hle a]
      · have he : E.p a * P.p i = 0 := calc
          _ = (E.p a * P.p (piece a)) * P.p i := by rw [hle]
          _ = 0 := by rw [mul_assoc, P.orth _ _ h, mul_zero]
        rw [if_neg h, he, map_zero]
    _ = t.τ (P.p i) := by rw [← map_sum, ← sum_mul, E.total, one_mul]

/-- False means a negative sign for the signal or a failed test for a
predicate. Division by zero gives zero on a null piece. -/
def missed (ok : α → Bool) (i : I) : ℝ :=
  ∑ a ∈ univ.filter (fun a => piece a = i), if ok a then 0 else t.τ (E.p a)

def conditional (ok : α → Bool) (i : I) : ℝ :=
  missed E t piece ok i / t.τ (P.p i)

lemma conditional_facts (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (ok : α → Bool) (i : I) :
    0 ≤ conditional E P t piece ok i ∧ conditional E P t piece ok i ≤ 1 ∧
    t.τ (P.p i) * conditional E P t piece ok i = missed E t piece ok i := by
  have hn : 0 ≤ missed E t piece ok i := by
    refine sum_nonneg fun a _ => ?_
    split
    · exact le_rfl
    · exact trace_nonneg E t a
  have hu : missed E t piece ok i ≤ t.τ (P.p i) := by
    rw [← piece_trace E P t piece hle i]
    refine sum_le_sum fun a _ => ?_
    split
    · exact trace_nonneg E t a
    · exact le_rfl
  unfold conditional
  refine ⟨div_nonneg hn (trace_nonneg P t i), ?_⟩
  by_cases hz : t.τ (P.p i) = 0
  · have hm := le_antisymm (hu.trans_eq hz) hn
    simp [hz, hm]
  have hp := lt_of_le_of_ne (trace_nonneg P t i) (Ne.symm hz)
  exact ⟨(div_le_iff₀ hp).mpr (by simpa using hu), mul_div_cancel₀ _ hz⟩

/-- Each piece may use its own predicate. At a given atom the resulting
global test uses exactly the predicate of the atom's piece. -/
lemma weighted_total (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (ok : I → α → Bool) :
    (∑ i, t.τ (P.p i) * conditional E P t piece (ok i) i) =
      ∑ a, if ok (piece a) a then 0 else t.τ (E.p a) := by
  calc
    _ = ∑ i, missed E t piece (ok i) i := sum_congr rfl fun i _ =>
      (conditional_facts E P t piece hle (ok i) i).2.2
    _ = _ := by
      simp only [missed, sum_filter]
      rw [sum_comm]
      simp

/-- The factor four converts disagreement probabilities to squared distances
exactly, before any maximum or sum over test types. -/
theorem assembled_identity {K : Type*}
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (L R : K → α → Bool) (pick : I → K) :
    t.Q (E.sign (fun a => L (pick (piece a)) a) -
         E.sign (fun a => R (pick (piece a)) a)) =
      4 * ∑ i, t.τ (P.p i) *
        conditional E P t piece (fun a => decide (L (pick i) a = R (pick i) a)) i := by
  rw [E.sign_disagreement, weighted_total E P t piece hle
    (fun i a => decide (L (pick i) a = R (pick i) a))]
  simp

variable [Fintype T] {S : T → Type*} [∀ u, Fintype (S u)]

/-- Direct selection from a flip, a rounded signal and squared test errors
on assembled signs. Each ε is a bound on squared distance for one type.
No factor depending on the size of an instance set or partition occurs. -/
theorem from_sign (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (x j : A) (hj : Un j) (b : α → Bool)
    (hflip : t.Q (j * x * star j + x) ≤ 1 / 64)
    (hround : t.Q (P.block (fun _ => x) - E.sign b) ≤ 1 / 256)
    (bad : Finset I) (hbad : (∑ i ∈ bad, t.τ (P.p i)) ≤ 1 / 8)
    (L R : ∀ u, S u → α → Bool) (ε : T → ℝ) (hε : ∀ u, 0 ≤ ε u)
    (hQ : ∀ u (pick : I → S u),
      t.Q (E.sign (fun a => L u (pick (piece a)) a) -
           E.sign (fun a => R u (pick (piece a)) a)) ≤ ε u) :
    ∃ i, i ∉ bad ∧ 0 < t.τ (P.p i) ∧ 1 / 4 ≤ conditional E P t piece b i ∧
      ∀ u k, conditional E P t piece (fun a => decide (L u k a = R u k a)) i ≤
        2 * ∑ v, ε v := by
  have hw : (∑ i, t.τ (P.p i)) = 1 := by rw [← map_sum, P.total, hone]
  have hmean : 7 / 16 ≤ ∑ i, t.τ (P.p i) * conditional E P t piece b i := by
    rw [weighted_total E P t piece hle (fun _ => b)]
    exact E.negative_margin P t hstar hone x j hj b hflip hround
  let f (u : T) (i : I) (k : S u) :=
    conditional E P t piece (fun a => decide (L u k a = R u k a)) i
  have hf (u : T) (i : I) (k : S u) : 0 ≤ f u i k :=
    (conditional_facts E P t piece hle _ i).1
  have hb (u : T) (pick : I → S u) :
      (∑ i, t.τ (P.p i) * f u i (pick i)) ≤ ε u / 4 := by
    have h := hQ u pick
    rw [assembled_identity E P t piece hle (L u) (R u) pick] at h
    unfold f
    linarith only [h]
  obtain ⟨i, hi, hp, hs, hall⟩ := Selection.simultaneousSelection
    (fun i => t.τ (P.p i)) (conditional E P t piece b) bad (trace_nonneg P t)
    hw (fun i => (conditional_facts E P t piece hle b i).2.1) hmean hbad
    f hf (fun u => ε u / 4) (fun u => div_nonneg (hε u) (by norm_num)) hb
  refine ⟨i, hi, hp, hs, fun u k => (hall u k).trans ?_⟩
  simp only [div_eq_mul_inv, ← sum_mul]
  exact le_of_eq (by ring)

/-- Concrete matrix version, with the signal fixed by the original atom
traces of x. An arbitrary comparison sign c suffices for the approximation
hypothesis. Both conditional probabilities are stated as actual trace sums. -/
theorem matrix_extract {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (atoms : Resolution α (Matrix n n ℂ)) (pieces : Resolution I (Matrix n n ℂ))
    (whichPiece : α → I) (hle : ∀ a, atoms.p a * pieces.p (whichPiece a) = atoms.p a)
    (x j : Matrix n n ℂ) (hj : Un j) (c : α → Bool)
    (hflip : (matrixTrace n).Q (j * x * star j + x) ≤ 1 / 64)
    (hround : (matrixTrace n).Q (pieces.block (fun _ => x) - atoms.sign c) ≤ 1 / 256)
    (bad : Finset I) (hbad : (∑ i ∈ bad, (matrixTrace n).τ (pieces.p i)) ≤ 1 / 8)
    (L R : ∀ u, S u → α → Bool) (ε : T → ℝ) (hε : ∀ u, 0 ≤ ε u)
    (hQ : ∀ u (pick : I → S u),
      (matrixTrace n).Q (atoms.sign (fun a => L u (pick (whichPiece a)) a) -
                         atoms.sign (fun a => R u (pick (whichPiece a)) a)) ≤ ε u) :
    ∃ i, i ∉ bad ∧ 0 < (matrixTrace n).τ (pieces.p i) ∧
      1 / 4 ≤ (∑ a ∈ univ.filter (fun a => whichPiece a = i),
        if Resolution.positive (matrixTrace n) (atoms.p a) x then 0
        else (matrixTrace n).τ (atoms.p a)) / (matrixTrace n).τ (pieces.p i) ∧
      ∀ u k, (∑ a ∈ univ.filter (fun a => whichPiece a = i),
        if L u k a = R u k a then 0 else (matrixTrace n).τ (atoms.p a)) /
          (matrixTrace n).τ (pieces.p i) ≤ 2 * ∑ v, ε v := by
  have hnear := atoms.matrix_predetermined_nearest pieces whichPiece hle
    (fun _ : Unit => x) (fun _ => ()) c
  have result := from_sign atoms pieces (matrixTrace n) whichPiece
    (matrixTrace_star n) (matrixTrace_one n) hle x j hj
    (fun a => Resolution.positive (matrixTrace n) (atoms.p a) x)
    hflip (hnear.trans hround) bad hbad L R ε hε hQ
  simpa only [conditional, missed, decide_eq_true_eq] using result


end Sec7.Extract
