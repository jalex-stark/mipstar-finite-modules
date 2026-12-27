import Support.Sec7.Bins
import Support.Sec7.Overlap
import Support.Sec7.Words

/-!
# Two-sided sign transport, permutations, and moved mass

The input is transport to some sign for each generator and each sign in both
directions. The output uses the same permutations for every sign and word.
Formal inverses use the adjoint and inverse permutation even for involutions.
All errors below are squared trace norms.
-/

noncomputable section
open Finset
namespace Sec7.BinTransport

variable {A α S : Type*} [Ring A] [StarRing A] [Fintype α]

/-- The action on functions induced by a permutation of vertices. -/
def push (σ : Equiv.Perm α) (b : α → Bool) : α → Bool := fun x => b (σ.symm x)

def letters (u : S → A) : S ⊕ S → A :=
  Sum.elim u (fun s => star (u s))

def permutations (σ : S → Equiv.Perm α) : S ⊕ S → Equiv.Perm α :=
  Sum.elim σ (fun s => (σ s).symm)

/-- The leftmost generator acts last. -/
def action (σ : S → Equiv.Perm α) : List S → Equiv.Perm α
  | [] => Equiv.refl α
  | s :: w => (action σ w).trans (σ s)

def permWord (σ : S → Equiv.Perm α) (w : List (S ⊕ S)) := action (permutations σ) w

variable (E : Resolution α A) (t : Tr A)

def Implements (u : A) (σ : Equiv.Perm α) (η : ℝ) : Prop :=
  ∀ b, t.Q (u * E.sign b - E.sign (push σ b) * u) ≤ η

/-- The same bound realizes the inverse pair, using self-adjoint signs. -/
theorem inverse (u : A) (σ : Equiv.Perm α) (η : ℝ)
    (h : Implements E t u σ η) : Implements E t (star u) σ.symm η := by
  intro b
  have hpush : push σ (push σ.symm b) = b := by funext x; simp [push]
  have hb := h (push σ.symm b)
  rw [hpush, ← t.Q_star, star_sub, star_mul, star_mul, E.sign_star, E.sign_star,
    t.Q_sub_swap] at hb
  exact hb

theorem lettersUn (u : S → A) (hu : ∀ s, Un (u s)) : ∀ s, Un (letters u s) := by
  intro s
  cases s with
  | inl a => exact hu a
  | inr a =>
    change Un (star (u a))
    exact ⟨by simpa using (hu a).right, by simpa using (hu a).left⟩

/-- Fixed-word telescoping uses unitary invariance on both sides of the error. -/
theorem telescope (u : S → A) (hu : ∀ s, Un (u s)) (σ : S → Equiv.Perm α)
    (η : ℝ) (bound : ∀ s, Implements E t (u s) (σ s) η) (w : List S) :
    Implements E t (word u w) (action σ w) ((w.length : ℝ)^2 * η) := by
  induction w with
  | nil =>
    intro b
    change t.Q (word u [] * E.sign b - E.sign b * word u []) ≤ _
    simp
  | cons s w ih =>
    intro b
    by_cases hw : w = []
    · subst w
      change t.Q (word u [s] * E.sign b - E.sign (push (σ s) b) * word u [s]) ≤ _
      simpa using bound s b
    have hk : (0:ℝ) < w.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hw)
    let c := push (action σ w) b
    let d := push (σ s) c
    have eq : word u (s :: w) * E.sign b - E.sign (push (action σ (s :: w)) b) * word u (s :: w) =
        (u s * E.sign c - E.sign d * u s) * word u w +
        u s * (word u w * E.sign b - E.sign c * word u w) := by
      change word u (s :: w) * E.sign b - E.sign d * word u (s :: w) = _
      rw [cons_word]
      noncomm_ring
    rw [eq, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_left _ hk
    refine (t.weighted _ _ w.length).trans ?_
    rw [t.un_right (word_un u hu w), t.un_left (hu s)]
    calc
      _ ≤ ((w.length : ℝ) + 1) * ((w.length : ℝ) * η + (w.length : ℝ)^2 * η) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (bound s c) hk.le) (ih b))
          (add_nonneg hk.le zero_le_one)
      _ = _ := by ring

theorem signedWord (u : S → A) (hu : ∀ s, Un (u s)) (σ : S → Equiv.Perm α)
    (η : ℝ) (bound : ∀ s, Implements E t (u s) (σ s) η) (w : List (S ⊕ S)) :
    Implements E t (word (letters u) w) (permWord σ w) ((w.length : ℝ)^2 * η) := by
  refine telescope E t (letters u) (lettersUn u hu) (permutations σ) η ?_ w
  intro s
  cases s with
  | inl a => exact bound a
  | inr a => exact inverse E t _ _ _ (bound a)

variable [DecidableEq α]

def moved (v : α → ℝ) (σ : Equiv.Perm α) : ℝ :=
  ∑ x, if σ x = x then 0 else v x

/-- The full Boolean cube detects moved mass in the original trace weights,
without assuming exact invariance of those weights under the permutation. -/
theorem relator (u : A) (σ : Equiv.Perm α) (η : ℝ)
    (h : Implements E t u σ η) :
    moved (E.mass t) σ ≤ η + 4 * t.Q (u - 1) := by
  have hs (b : α → Bool) :
      (∑ x, E.mass t x * (Collision.sign b (σ x) - Collision.sign b x)^2) ≤
        2 * η + 8 * t.Q (u - 1) := by
    let c := fun x => b (σ x)
    have hp : push σ c = b := by funext x; simp [push, c]
    have hb := h c
    rw [hp] at hb
    have hdiff : E.sign c - E.sign b =
        (u * E.sign c - E.sign b * u) - ((u-1) * E.sign c - E.sign b * (u-1)) := by
      noncomm_ring
    have hc := t.minus ((u-1) * E.sign c) (E.sign b * (u-1))
    rw [t.un_right (E.sign_unitary c), t.un_left (E.sign_unitary b)] at hc
    have he : (∑ x, E.mass t x * (Collision.sign b (σ x) - Collision.sign b x)^2) =
        t.Q (E.sign c - E.sign b) := by
      rw [E.sign_disagreement, mul_sum]
      apply sum_congr rfl
      intro x _
      cases e : b (σ x) <;> cases e' : b x <;>
        simp [c, Collision.sign, e, e', Resolution.mass] <;> ring
    rw [he, hdiff]
    refine (t.minus _ _).trans ?_
    linarith only [hb, hc]
  have hh := sum_le_sum (s := univ) (fun b _ => hs b)
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  have hpos : (0 : ℝ) < Fintype.card (α → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : Collision.avg (fun b : α → Bool =>
        ∑ x, E.mass t x * (Collision.sign b (σ x) - Collision.sign b x)^2) ≤
      2 * η + 8 * t.Q (u - 1) := by
    unfold Collision.avg
    rw [div_le_iff₀ hpos, mul_comm _ (Fintype.card (α → Bool) : ℝ)]
    exact hh
  rw [Collision.moved_weight] at havg
  unfold moved
  linarith only [havg]

/-- On each retained pair the transported and prescribed signs coincide.
Every unrecovered unit of overlap costs at most four in squared distance. -/
theorem realize (u : A) (σ : Equiv.Perm α) :
    Implements E t u σ
      (4 * ∑ x, ∑ y, if σ x = y then 0 else E.overlap E t u x y) := by
  intro b
  rw [E.transport]
  unfold Collision.distanceSq Collision.loss
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases he : σ x = y
  · subst y
    simp [Collision.sign, push]
  · have hv : (Collision.sign b x - Collision.sign (push σ b) y)^2 ≤ (4:ℝ) := by
      unfold Collision.sign
      split <;> split <;> norm_num
    rw [if_neg he, mul_comm 4]
    exact mul_le_mul_of_nonneg_left hv (t.nn _)

variable [Fintype S]

/-- A single bound on the sum of missed overlaps suffices uniformly over
generators and sign tables. -/
theorem realizeAll (u : S → A) (σ : S → Equiv.Perm α) (r : ℝ)
    (hm : Bins.missed (fun s => E.overlap E t (u s)) σ ≤ r) :
    ∀ s, Implements E t (u s) (σ s) (4 * r) := by
  intro s b
  refine (realize E t (u s) (σ s) b).trans ?_
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hm) (by norm_num)
  unfold Bins.missed
  apply single_le_sum (f := fun a => ∑ x, ∑ y,
    if σ a x = y then 0 else E.overlap E t (u a) x y) _ (mem_univ s)
  intro i _
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  split
  · exact le_rfl
  · exact t.nn _

/-- All conclusions share the same grid, permutations, and mean weights.
The parameter r controls the total missed mass before conversion to sign error. -/
structure Realization (u : S → A) (d r shift : ℝ) (σ : S → Equiv.Perm α) : Prop where
  range : 0 ≤ shift ∧ shift < 1
  bins : ∀ s x, Bins.grid (E.mass t) d shift (σ s x) = Bins.grid (E.mass t) d shift x
  invariant : ∀ s x,
    Bins.mean (Bins.grid (E.mass t) d shift) (E.mass t) (σ s x) =
    Bins.mean (Bins.grid (E.mass t) d shift) (E.mass t) x
  total : (∑ x, Bins.mean (Bins.grid (E.mass t) d shift) (E.mass t) x) = t.τ 1
  distortion : ∀ x, Bins.mean (Bins.grid (E.mass t) d shift) (E.mass t) x ≤
    Real.exp d * E.mass t x ∧ E.mass t x ≤
    Real.exp d * Bins.mean (Bins.grid (E.mass t) d shift) (E.mass t) x
  missed : Bins.missed (fun s => E.overlap E t (u s)) σ ≤ r
  generators : ∀ s, Implements E t (u s) (σ s) (4 * r)
  words : ∀ w : List (S ⊕ S), Implements E t (word (letters u) w) (permWord σ w)
    ((w.length : ℝ)^2 * (4 * r))
  originalMoved : ∀ w : List (S ⊕ S), moved (E.mass t) (permWord σ w) ≤
    (w.length : ℝ)^2 * (4 * r) + 4 * t.Q (word (letters u) w - 1)
  meanMoved : ∀ w : List (S ⊕ S),
    moved (Bins.mean (Bins.grid (E.mass t) d shift) (E.mass t)) (permWord σ w) ≤
      Real.exp d * ((w.length : ℝ)^2 * (4 * r) + 4 * t.Q (word (letters u) w - 1))

def budget (ε δ : S → ℝ) (d : ℝ) : ℝ :=
  (∑ s, (ε s + δ s)) + (∑ s, (ε s + δ s)) / d

/-- Starting only with two-sided sign approximations, realize all signed words.
No compatible choice of the original approximating signs is assumed. -/
theorem transport [Nonempty α] (u : S → A) (hu : ∀ s, Un (u s))
    (he : ∀ x, 0 < E.mass t x) (ε δ : S → ℝ) (d : ℝ) (hd : 0 < d)
    (back : ∀ s b, ∃ c, t.Q (star (u s) * E.sign b - E.sign c * star (u s)) ≤ ε s)
    (forward : ∀ s b, ∃ c, t.Q (u s * E.sign b - E.sign c * u s) ≤ δ s) :
    ∃ (shift : ℝ) (σ : S → Equiv.Perm α),
      Realization E t u d (budget ε δ d) shift σ := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun s =>
    E.matrix_matching E t (u s) (hu s) he he (ε s) (δ s) (back s) (forward s)
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hf
  obtain ⟨shift, σ, h0, h1, hbin, _, hmiss⟩ :=
    Bins.fromMatching (fun s => E.overlap E t (u s)) (E.mass t)
      (fun _ _ _ => t.nn _) he (fun s => E.rows E t (u s) (hu s))
      (fun s => E.cols E t (u s) (hu s)) f g
      (∑ s, (ε s + δ s)) (∑ s, (ε s + δ s)) d hd
      (by exact sum_le_sum fun s _ => (hg s).2.2.1)
      (by exact sum_le_sum fun s _ => (hg s).2.2.2)
  let bin := Bins.grid (E.mass t) d shift
  have hratio := Bins.mean_bounds bin (E.mass t) (Real.exp d)
    (Bins.grid_ratio (E.mass t) he d shift hd)
  have hgen := realizeAll E t u σ (budget ε δ d) hmiss
  have hwords := signedWord E t u hu σ _ hgen
  have hmove := fun w => relator E t _ _ _ (hwords w)
  refine ⟨shift, σ, ⟨⟨h0, h1⟩, hbin, fun s x => Bins.mean_eq _ _ (hbin s x),
    ?_, hratio, hmiss, hgen, hwords, hmove, ?_⟩⟩
  · rw [Bins.mean_sum]
    simp only [Resolution.mass, ← map_sum, E.total]
  · intro w
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmove w) (Real.exp_pos d).le)
    unfold moved
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    by_cases h : permWord σ w x = x
    · simp [h]
    · rw [if_neg h, if_neg h]
      exact (hratio x).1

/-- In complex matrices the new weights sum to one. -/
theorem matrixTransport [Nonempty α] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (atoms : Resolution α (Matrix n n ℂ)) (u : S → Matrix n n ℂ) (hu : ∀ s, Un (u s))
    (he : ∀ x, 0 < atoms.mass (matrixTrace n) x) (ε δ : S → ℝ) (d : ℝ) (hd : 0 < d)
    (back : ∀ s b, ∃ c, (matrixTrace n).Q
      (star (u s) * atoms.sign b - atoms.sign c * star (u s)) ≤ ε s)
    (forward : ∀ s b, ∃ c, (matrixTrace n).Q
      (u s * atoms.sign b - atoms.sign c * u s) ≤ δ s) :
    ∃ (shift : ℝ) (σ : S → Equiv.Perm α),
      Realization atoms (matrixTrace n) u d (budget ε δ d) shift σ ∧
      (∑ x, Bins.mean (Bins.grid (atoms.mass (matrixTrace n)) d shift)
          (atoms.mass (matrixTrace n)) x) = 1 := by
  obtain ⟨shift, σ, h⟩ := transport atoms (matrixTrace n) u hu he ε δ d hd back forward
  exact ⟨shift, σ, h, h.total.trans (matrixTrace_one n)⟩


end Sec7.BinTransport
