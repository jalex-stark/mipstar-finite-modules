import Support.Sec7.Blocks

/-!
# Predetermined signs and simultaneous piecewise choices

The real part of the normalized trace is invariant under taking adjoints.
We use this explicitly, since the abstract structure 'Tr' need not impose it.
A Boolean value of 'true' denotes the positive sign, including at ties.
-/

noncomputable section
open Finset
namespace Sec7

open Matrix in
theorem matrixTrace_star (n : Type*) [Fintype n] [DecidableEq n]
    (x : Matrix n n ℂ) : (matrixTrace n).τ (star x) = (matrixTrace n).τ x := by
  change (star x).trace.re / (Fintype.card n : ℝ) = x.trace.re / (Fintype.card n : ℝ)
  simp only [trace, diag_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.conj_re]

theorem matrixTrace_one (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    (matrixTrace n).τ 1 = 1 := by
  change (1 : Matrix n n ℂ).trace.re / (Fintype.card n : ℝ) = 1
  rw [Matrix.trace_one, Complex.natCast_re, div_self]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

namespace Resolution

variable {A α I J : Type*} [Ring A] [StarRing A] [Fintype α] [Fintype I]

def signedAtom (p : A) (b : Bool) : A := if b then p else -p

/-- An arbitrary sign in the algebra spanned by the atom projections. -/
def sign (E : Resolution α A) (b : α → Bool) : A :=
  ∑ a, signedAtom (E.p a) (b a)

/-- This depends only on one atom and one word, before making any choices. -/
def positive (t : Tr A) (p x : A) : Bool := decide (0 ≤ t.τ (p * x))

variable (E : Resolution α A) (P : Resolution I A) (t : Tr A)

lemma mul_sign (b : α → Bool) (a : α) :
    E.p a * E.sign b = signedAtom (E.p a) (b a) := by
  classical
  unfold sign
  rw [mul_sum, sum_eq_single a]
  · cases b a <;> simp [signedAtom, (E.proj a).sq]
  · intro c _ hc
    cases b c <;> simp [signedAtom, E.orth a c (Ne.symm hc)]
  · simp

lemma sign_star (b : α → Bool) : star (E.sign b) = E.sign b := by
  unfold sign
  rw [star_sum]
  refine sum_congr rfl fun a _ => ?_
  cases b a <;> simp [signedAtom, (E.proj a).symm]

lemma sign_square (b : α → Bool) : E.sign b * E.sign b = 1 := by
  conv_lhs => lhs; unfold sign
  rw [sum_mul, ← E.total]
  refine sum_congr rfl fun a _ => ?_
  have h := E.mul_sign b a
  cases hb : b a <;> simp [hb, signedAtom] at h ⊢ <;> simp [h]

lemma sign_unitary (b : α → Bool) : Un (E.sign b) := by
  constructor <;> rw [E.sign_star, E.sign_square]

lemma Q_sub_sign (x : A) (b : α → Bool) :
    t.Q (x - E.sign b) = ∑ a, t.Q (E.p a * x - signedAtom (E.p a) (b a)) := by
  rw [← E.split t (x - E.sign b)]
  simp only [mul_sub, E.mul_sign]

/-- The difference in squared losses for the negative and positive signs. -/
lemma atom_gap (hstar : ∀ x, t.τ (star x) = t.τ x)
    (x : A) {e : A} (he : Proj e) :
    t.Q (e * x - -e) = t.Q (e * x - e) + 4 * t.τ (e * x) := by
  have hc : t.τ (star (e * x) * e) = t.τ (e * x) := by
    rw [← hstar, star_mul, he.symm, star_star, ← mul_assoc, he.sq]
  have hd : t.τ (star e * (e * x)) = t.τ (e * x) := by
    rw [he.symm, ← mul_assoc, he.sq]
  rw [sub_neg_eq_add]
  simp only [Tr.Q, star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub,
    map_add, map_sub, hc, hd]
  ring

lemma atom_nearest (hstar : ∀ x, t.τ (star x) = t.τ x)
    (x : A) {e : A} (he : Proj e) (b : Bool) :
    t.Q (e * x - signedAtom e (positive t e x)) ≤
      t.Q (e * x - signedAtom e b) := by
  have gap := atom_gap t hstar x he
  rw [sub_neg_eq_add] at gap
  by_cases h : 0 ≤ t.τ (e * x) <;>
    cases b <;> simp [positive, signedAtom, h] <;> linarith

lemma nearest (hstar : ∀ x, t.τ (star x) = t.τ x) (x : A) (b : α → Bool) :
    t.Q (x - E.sign (fun a => positive t (E.p a) x)) ≤ t.Q (x - E.sign b) := by
  rw [E.Q_sub_sign, E.Q_sub_sign]
  exact sum_le_sum fun a _ => atom_nearest t hstar x (E.proj a) (b a)

/-- An atom supported under a piece sees exactly the trace of the chosen word.
The inclusion of projections is stated as e pᵢ = e. -/
lemma atom_block_trace (u : I → A) {e : A} (he : Proj e)
    (i : I) (hle : e * P.p i = e) :
    t.τ (e * P.block u) = t.τ (e * u i) := by
  classical
  have hl : P.p i * e = e := by
    simpa only [star_mul, (P.proj i).symm, he.symm] using congrArg star hle
  unfold block
  rw [mul_sum, sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, hle, t.cycle _ (P.p i), ← mul_assoc, hl]
  · intro j _ hj
    have ho : e * P.p j = 0 := calc
      _ = (e * P.p i) * P.p j := by rw [hle]
      _ = 0 := by rw [mul_assoc, P.orth i j (Ne.symm hj), mul_zero]
    rw [← mul_assoc, ← mul_assoc, ho, zero_mul, zero_mul]
  · simp

/-- The same fixed atom-by-word table minimizes error for every choice of
a word on each piece, even when the choice depends on that entire table. -/
theorem predetermined_nearest (hstar : ∀ x, t.τ (star x) = t.τ x)
    (piece : α → I) (hle : ∀ a, E.p a * P.p (piece a) = E.p a)
    (w : J → A) (pick : I → J) (b : α → Bool) :
    t.Q (P.block (fun i => w (pick i)) -
      E.sign (fun a => positive t (E.p a) (w (pick (piece a))))) ≤
    t.Q (P.block (fun i => w (pick i)) - E.sign b) := by
  have h (a : α) :
      positive t (E.p a) (P.block fun i => w (pick i)) =
        positive t (E.p a) (w (pick (piece a))) := by
    unfold positive
    rw [P.atom_block_trace t _ (E.proj a) (piece a) (hle a)]
  simpa only [h] using E.nearest t hstar (P.block fun i => w (pick i)) b

/-- Concrete square-distance inequality for the normalized matrix trace. -/
theorem matrix_predetermined_nearest {n : Type*} [Fintype n] [DecidableEq n]
    (atoms : Resolution α (Matrix n n ℂ)) (pieces : Resolution I (Matrix n n ℂ))
    (piece : α → I) (hle : ∀ a, atoms.p a * pieces.p (piece a) = atoms.p a)
    (w : J → Matrix n n ℂ) (pick : I → J) (b : α → Bool) :
    (matrixTrace n).Q (pieces.block (fun i => w (pick i)) -
      atoms.sign (fun a => positive (matrixTrace n) (atoms.p a) (w (pick (piece a))))) ≤
    (matrixTrace n).Q (pieces.block (fun i => w (pick i)) - atoms.sign b) :=
  atoms.predetermined_nearest pieces (matrixTrace n) (matrixTrace_star n) piece hle w pick b

/-- Squared distance of two signs is four times the disagreement mass. -/
theorem sign_disagreement (b c : α → Bool) :
    t.Q (E.sign b - E.sign c) =
      4 * ∑ a, if b a = c a then 0 else t.τ (E.p a) := by
  rw [E.Q_sub_sign, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [E.mul_sign]
  cases b a <;> cases c a <;>
    simp [signedAtom, Tr.Q, star_add, star_sub, (E.proj a).symm,
      add_mul, mul_add, sub_mul, mul_sub, (E.proj a).sq] <;> ring

/-- Constant assignments preserve the full trace, even if there is leakage. -/
lemma trace_constant (x : A) : t.τ (P.block (fun _ => x)) = t.τ x := by
  unfold block
  rw [map_sum]
  calc
    _ = ∑ i, t.τ (P.p i * x) := by
      refine sum_congr rfl fun i _ => ?_
      rw [t.cycle _ (P.p i), ← mul_assoc, (P.proj i).sq]
    _ = t.τ x := by rw [← map_sum, ← sum_mul, P.total, one_mul]

/-- Recover negative mass from the trace of a sign. -/
lemma trace_sign (b : α → Bool) :
    t.τ (E.sign b) = t.τ 1 - 2 * ∑ a, if b a then 0 else t.τ (E.p a) := by
  unfold sign
  rw [← E.total, map_sum, map_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  cases b a <;> simp [signedAtom]
  ring

/-- The trace bound follows by testing positivity on 1 - k • x.
Natural numbers k suffice for the explicit constants below. -/
lemma trace_bound (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (x : A) (k : ℕ) :
    2 * (k : ℝ) * t.τ x ≤ 1 + (k : ℝ) * k * t.Q x := by
  have h := t.nn (1 - k • x)
  simp only [Tr.Q, star_sub, star_one, star_nsmul, sub_mul, mul_sub,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, map_sub,
    map_nsmul, hstar, hone] at h ⊢
  simp only [nsmul_eq_mul] at h
  linarith

/-- A finite sufficient condition for the 7/16 signal hypothesis of
Selection.lean. Both input errors are squared normalized distances. -/
theorem negative_margin (hstar : ∀ x, t.τ (star x) = t.τ x) (hone : t.τ 1 = 1)
    (x j : A) (hj : Un j) (b : α → Bool)
    (hflip : t.Q (j * x * star j + x) ≤ 1 / 64)
    (hround : t.Q (P.block (fun _ => x) - E.sign b) ≤ 1 / 256) :
    7 / 16 ≤ ∑ a, if b a then 0 else t.τ (E.p a) := by
  have hc : t.τ (j * x * star j) = t.τ x := by
    rw [t.cycle _ (star j), ← mul_assoc, hj.left, one_mul]
  have h1 := trace_bound t hstar hone (j * x * star j + x) 8
  rw [map_add, hc] at h1
  have h2 := trace_bound t hstar hone (E.sign b - P.block (fun _ => x)) 16
  rw [map_sub, E.trace_sign, P.trace_constant, hone, t.Q_sub_swap] at h2
  norm_num at h1 h2
  linarith

theorem matrix_negative_margin {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (atoms : Resolution α (Matrix n n ℂ)) (pieces : Resolution I (Matrix n n ℂ))
    (x j : Matrix n n ℂ) (hj : Un j) (b : α → Bool)
    (hflip : (matrixTrace n).Q (j * x * star j + x) ≤ 1 / 64)
    (hround : (matrixTrace n).Q (pieces.block (fun _ => x) - atoms.sign b) ≤ 1 / 256) :
    7 / 16 ≤ ∑ a, if b a then 0 else (matrixTrace n).τ (atoms.p a) :=
  atoms.negative_margin pieces (matrixTrace n) (matrixTrace_star n) (matrixTrace_one n)
    x j hj b hflip hround

end Resolution

end Sec7
