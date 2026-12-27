import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Game.Basic
import LeanMipstar.Semidecide.Cert

/-!
# The certificate checker

`check C a b w` decodes from the list `w` a dimension pair `(dA, dB)`, a scale `T`, Gaussian
integer matrices `K^x_a ∈ M_dA(ℤ[i])`, `L^y_b ∈ M_dB(ℤ[i])` and a Gaussian integer vector `v`
indexed by `Fin dA × Fin dB`, and tests, in natural-number arithmetic:

* `T² · ‖v‖² · total > 0`;
* `T · 1 - ∑_a (K^x_a)ᴴ K^x_a` and `T · 1 - ∑_b (L^y_b)ᴴ L^y_b` are weakly diagonally dominant,
  measuring an entry `z` by `|Re z| + |Im z|`;
* `a / (b + 1) < num / (T² ‖v‖² total)` (cross-multiplied), where
  `num = ∑_{x,y} w(x,y) ∑_{(a,b) winning} Re ⟨v, (Kᴴ K ⊗ Lᴴ L) v⟩`.

Integers are pairs of naturals `(p, q) ↦ p - q`, Gaussian integers pairs of those.

The main result here is `Raw.ok_iff`: the checker accepts exactly when the decoded complex data
satisfy the real-number conditions `RealGood`.
-/

open scoped Kronecker ComplexOrder
open Matrix

namespace MIPStar
namespace Semidecide

/-! ### Natural-number arithmetic -/

/-- The bounded sum `∑_{i < n} f i`, as a left fold. -/
def nsum (n : ℕ) (f : ℕ → ℕ) : ℕ := (List.range n).foldl (fun s i => s + f i) 0

lemma foldl_add_shift (l : List ℕ) (f : ℕ → ℕ) (s : ℕ) :
    l.foldl (fun t i => t + f i) s = s + l.foldl (fun t i => t + f i) 0 := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, ih (0 + f x)]; ring

lemma nsum_eq (n : ℕ) (f : ℕ → ℕ) : nsum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nsum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, Finset.sum_range_succ]

/-- The value of a pair of naturals as an integer. -/
def zval (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) - z.2

/-- Sum of pair-integers. -/
def zadd (z w : ℕ × ℕ) : ℕ × ℕ := (z.1 + w.1, z.2 + w.2)

/-- Product of pair-integers. -/
def zmul (z w : ℕ × ℕ) : ℕ × ℕ := (z.1 * w.1 + z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Negation of a pair-integer. -/
def zneg (z : ℕ × ℕ) : ℕ × ℕ := (z.2, z.1)

/-- Absolute value of a pair-integer, as a natural number. -/
def zabs (z : ℕ × ℕ) : ℕ := (z.1 - z.2) + (z.2 - z.1)

/-- Bounded sum of pair-integers. -/
def zsum (n : ℕ) (f : ℕ → ℕ × ℕ) : ℕ × ℕ := (nsum n fun i => (f i).1, nsum n fun i => (f i).2)

@[simp] lemma zval_zadd (z w : ℕ × ℕ) : zval (zadd z w) = zval z + zval w := by
  simp only [zval, zadd]; push_cast; ring

@[simp] lemma zval_zmul (z w : ℕ × ℕ) : zval (zmul z w) = zval z * zval w := by
  simp only [zval, zmul]; push_cast; ring

@[simp] lemma zval_zneg (z : ℕ × ℕ) : zval (zneg z) = -zval z := by
  simp only [zval, zneg]; ring

lemma zabs_eq (z : ℕ × ℕ) : (zabs z : ℤ) = |zval z| := by
  simp only [zabs, zval]
  rcases le_total z.1 z.2 with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, abs_of_nonpos (by omega)]; push_cast [h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, abs_of_nonneg (by omega)]; push_cast [h]; ring

@[simp] lemma zval_zsum (n : ℕ) (f : ℕ → ℕ × ℕ) :
    zval (zsum n f) = ∑ i ∈ Finset.range n, zval (f i) := by
  simp only [zval, zsum, nsum_eq]; push_cast; rw [Finset.sum_sub_distrib]

/-! ### Gaussian integers -/

/-- A Gaussian integer as a pair of pair-integers. -/
abbrev GZ := (ℕ × ℕ) × (ℕ × ℕ)

/-- The complex value of a Gaussian integer. -/
def gval (g : GZ) : ℂ := ⟨(zval g.1 : ℝ), (zval g.2 : ℝ)⟩

/-- Product of Gaussian integers. -/
def gmul (g h : GZ) : GZ :=
  (zadd (zmul g.1 h.1) (zneg (zmul g.2 h.2)), zadd (zmul g.1 h.2) (zmul g.2 h.1))

/-- Conjugate of a Gaussian integer. -/
def gconj (g : GZ) : GZ := (g.1, zneg g.2)

/-- Sum of Gaussian integers. -/
def gadd (g h : GZ) : GZ := (zadd g.1 h.1, zadd g.2 h.2)

/-- Bounded sum of Gaussian integers. -/
def gsum (n : ℕ) (f : ℕ → GZ) : GZ := (zsum n fun i => (f i).1, zsum n fun i => (f i).2)

@[simp] lemma gval_gmul (g h : GZ) : gval (gmul g h) = gval g * gval h := by
  apply Complex.ext <;> simp [gval, gmul] <;> ring

@[simp] lemma gval_gconj (g : GZ) : gval (gconj g) = star (gval g) := by
  apply Complex.ext <;> simp [gval, gconj]

@[simp] lemma gval_gadd (g h : GZ) : gval (gadd g h) = gval g + gval h := by
  apply Complex.ext <;> simp [gval, gadd]

@[simp] lemma gval_gsum (n : ℕ) (f : ℕ → GZ) :
    gval (gsum n f) = ∑ i ∈ Finset.range n, gval (f i) := by
  apply Complex.ext <;> simp [gval, gsum, Complex.re_sum, Complex.im_sum]

lemma gval_re (g : GZ) : (gval g).re = zval g.1 := rfl

lemma gval_im (g : GZ) : (gval g).im = zval g.2 := rfl

/-! ### The data and the checker on raw (natural-number indexed) data -/

/-- Raw certificate data: dimensions, scale, and natural-number indexed Gaussian integer entries
`K x a r i`, `L y b s j`, `v i j`. -/
structure Raw where
  /-- Alice's dimension. -/
  dA : ℕ
  /-- Bob's dimension. -/
  dB : ℕ
  /-- The common scale. -/
  T : ℕ
  /-- Alice's matrices. -/
  K : ℕ → ℕ → ℕ → ℕ → GZ
  /-- Bob's matrices. -/
  L : ℕ → ℕ → ℕ → ℕ → GZ
  /-- The vector. -/
  v : ℕ → ℕ → GZ

namespace Raw

variable (C : CGame) (R : Raw)

/-- `(Kᴴ K)_{ik}`. -/
def P (x a i k : ℕ) : GZ := gsum R.dA fun r => gmul (gconj (R.K x a r i)) (R.K x a r k)

/-- `(Lᴴ L)_{jl}`. -/
def Q (y b j l : ℕ) : GZ := gsum R.dB fun s => gmul (gconj (R.L y b s j)) (R.L y b s l)

/-- `⟨v, (P ⊗ Q) v⟩` (a Gaussian integer). -/
def pvC (x y a b : ℕ) : GZ :=
  gsum R.dA fun i => gsum R.dB fun j => gsum R.dA fun k => gsum R.dB fun l =>
    gmul (gconj (R.v i j)) (gmul (gmul (R.P x a i k) (R.Q y b j l)) (R.v k l))

/-- The winning-part summand. -/
def winZ (x y a b : ℕ) : ℕ × ℕ := if (x, y, a, b) ∈ C.wins then (R.pvC x y a b).1 else (0, 0)

/-- The numerator. -/
def num : ℕ × ℕ :=
  zsum C.nX fun x => zsum C.nY fun y =>
    zmul (C.weight x y, 0) (zsum C.nA fun a => zsum C.nB fun b => R.winZ C x y a b)

/-- The total weight. -/
def total : ℕ := nsum C.nX fun x => nsum C.nY fun y => C.weight x y

/-- `‖v‖²`. -/
def vv : ℕ := nsum R.dA fun i => nsum R.dB fun j => zabs (R.v i j).1 ^ 2 + zabs (R.v i j).2 ^ 2

/-- The denominator. -/
def den : ℕ := R.T * R.T * R.vv * total C

/-- `∑_a P^x_a`. -/
def SA (x i j : ℕ) : GZ := gsum C.nA fun a => R.P x a i j

/-- `∑_b Q^y_b`. -/
def SB (y i j : ℕ) : GZ := gsum C.nB fun b => R.Q y b i j

/-- Diagonal dominance of row `i` of `T · 1 - S`. -/
abbrev domOK (S : ℕ → ℕ → GZ) (d i : ℕ) : Prop :=
  nsum d (fun j => if i = j then 0 else zabs (S i j).1 + zabs (S i j).2) + (S i i).1.1 ≤
    R.T + (S i i).1.2

/-- Number of failing rows of Alice's dominance conditions. -/
def badA : ℕ :=
  nsum C.nX fun x => nsum R.dA fun i => if R.domOK (R.SA C x) R.dA i then 0 else 1

/-- Number of failing rows of Bob's dominance conditions. -/
def badB : ℕ :=
  nsum C.nY fun y => nsum R.dB fun i => if R.domOK (R.SB C y) R.dB i then 0 else 1

/-- The checker on raw data. -/
abbrev ok (a b : ℕ) : Prop :=
  0 < R.den C ∧ R.badA C = 0 ∧ R.badB C = 0 ∧
    a * R.den C + (b + 1) * (R.num C).2 < (b + 1) * (R.num C).1

end Raw

/-! ### Decoding a witness list -/

/-- Entry `k` of the data part of a witness. -/
def ent (w : List ℕ) (k : ℕ) : ℕ := w.getD (k + 3) 0

/-- The Gaussian integer stored at key `k`. -/
def gent (w : List ℕ) (k : ℕ) : GZ :=
  ((ent w (4 * k), ent w (4 * k + 1)), (ent w (4 * k + 2), ent w (4 * k + 3)))

/-- The key of `K x a r i`. -/
def keyK (x a r i : ℕ) : ℕ := Nat.pair 0 (Nat.pair x (Nat.pair a (Nat.pair r i)))

/-- The key of `L y b s j`. -/
def keyL (y b s j : ℕ) : ℕ := Nat.pair 1 (Nat.pair y (Nat.pair b (Nat.pair s j)))

/-- The key of `v i j`. -/
def keyV (i j : ℕ) : ℕ := Nat.pair 2 (Nat.pair i j)

/-- Decode a witness list. -/
def decode (w : List ℕ) : Raw where
  dA := w.getD 0 0
  dB := w.getD 1 0
  T := w.getD 2 0
  K x a r i := gent w (keyK x a r i)
  L y b s j := gent w (keyL y b s j)
  v i j := gent w (keyV i j)

/-- **The checker.** -/
def check (C : CGame) (a b : ℕ) (w : List ℕ) : Bool := by
  exact decide ((decode w).ok C a b)

/-! ### The real-number meaning -/

section Real

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The real conditions certified by the checker, for complex data. -/
def RealGood (G : Game X Y A B) (c : ℝ) {dA dB : ℕ} (T : ℝ)
    (K : X → A → Matrix (Fin dA) (Fin dA) ℂ) (L : Y → B → Matrix (Fin dB) (Fin dB) ℂ)
    (v : Fin dA × Fin dB → ℂ) : Prop :=
  0 < T ∧ 0 < (star v ⬝ᵥ v).re ∧ 0 < G.total ∧
  (∀ x i, ∑ j, (if i = j then 0 else |((∑ a, (K x a)ᴴ * K x a) i j).re| +
      |((∑ a, (K x a)ᴴ * K x a) i j).im|) ≤ T - ((∑ a, (K x a)ᴴ * K x a) i i).re) ∧
  (∀ y i, ∑ j, (if i = j then 0 else |((∑ b, (L y b)ᴴ * L y b) i j).re| +
      |((∑ b, (L y b)ᴴ * L y b) i j).im|) ≤ T - ((∑ b, (L y b)ᴴ * L y b) i i).re) ∧
  c < certNum G (fun x a => (K x a)ᴴ * K x a) (fun y b => (L y b)ᴴ * L y b) v /
    (T * T * (star v ⬝ᵥ v).re * G.total)

end Real

namespace Raw

variable (C : CGame) (R : Raw)

/-- Alice's decoded complex matrices. -/
def Kc (x : Fin C.nX) (a : Fin C.nA) : Matrix (Fin R.dA) (Fin R.dA) ℂ :=
  fun r i => gval (R.K x a r i)

/-- Bob's decoded complex matrices. -/
def Lc (y : Fin C.nY) (b : Fin C.nB) : Matrix (Fin R.dB) (Fin R.dB) ℂ :=
  fun s j => gval (R.L y b s j)

/-- The decoded complex vector. -/
def vc : Fin R.dA × Fin R.dB → ℂ := fun p => gval (R.v p.1 p.2)

lemma gval_P (x : Fin C.nX) (a : Fin C.nA) (i k : Fin R.dA) :
    gval (R.P x a i k) = ((R.Kc C x a)ᴴ * R.Kc C x a) i k := by
  simp only [P, gval_gsum, gval_gmul, gval_gconj, Finset.sum_range, Matrix.mul_apply,
    conjTranspose_apply, Kc]

lemma gval_Q (y : Fin C.nY) (b : Fin C.nB) (j l : Fin R.dB) :
    gval (R.Q y b j l) = ((R.Lc C y b)ᴴ * R.Lc C y b) j l := by
  simp only [Q, gval_gsum, gval_gmul, gval_gconj, Finset.sum_range, Matrix.mul_apply,
    conjTranspose_apply, Lc]

lemma gval_pvC (x : Fin C.nX) (y : Fin C.nY) (a : Fin C.nA) (b : Fin C.nB) :
    gval (R.pvC x y a b) = star (R.vc) ⬝ᵥ ((((R.Kc C x a)ᴴ * R.Kc C x a) ⊗ₖ
      ((R.Lc C y b)ᴴ * R.Lc C y b)) *ᵥ R.vc) := by
  simp only [pvC, gval_gsum, gval_gmul, gval_gconj, Finset.sum_range]
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Pi.star_apply,
    Finset.mul_sum, vc, ← gval_P, ← gval_Q]

lemma winZ_eq (x : Fin C.nX) (y : Fin C.nY) (a : Fin C.nA) (b : Fin C.nB) :
    (zval (R.winZ C x y a b) : ℝ) = if C.toGame.V x y a b then
      pairVal ((R.Kc C x a)ᴴ * R.Kc C x a) ((R.Lc C y b)ᴴ * R.Lc C y b) R.vc else 0 := by
  by_cases h : ((x : ℕ), (y : ℕ), (a : ℕ), (b : ℕ)) ∈ C.wins
  · simp only [winZ, h, if_true, CGame.toGame, decide_true, pairVal, ← gval_pvC, gval_re]
  · simp only [winZ, h, if_false, CGame.toGame, decide_false, Bool.false_eq_true]
    simp [zval]

lemma num_eq : (zval (R.num C) : ℝ) = certNum C.toGame (fun x a => (R.Kc C x a)ᴴ * R.Kc C x a)
    (fun y b => (R.Lc C y b)ᴴ * R.Lc C y b) R.vc := by
  simp only [num, zval_zsum, zval_zmul, Finset.sum_range, certNum]
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hw : (zval (C.weight x y, 0) : ℝ) = C.toGame.w x y := by
    simp [zval, CGame.toGame]
  rw [hw]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact R.winZ_eq C x y a b

lemma total_eq : (total C : ℝ) = C.toGame.total := by
  simp only [total, nsum_eq, Game.total, CGame.toGame]
  push_cast
  simp only [Finset.sum_range]

lemma vv_eq : (R.vv : ℝ) = (star R.vc ⬝ᵥ R.vc).re := by
  simp only [vv, nsum_eq, dotProduct, Fintype.sum_prod_type, Complex.re_sum, Pi.star_apply]
  push_cast
  simp only [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 := zabs_eq (R.v i j).1
  have h2 := zabs_eq (R.v i j).2
  have e1 : ((zabs (R.v i j).1 : ℤ) : ℝ) = |((zval (R.v i j).1 : ℤ) : ℝ)| := by
    rw [h1]; push_cast; rfl
  have e2 : ((zabs (R.v i j).2 : ℤ) : ℝ) = |((zval (R.v i j).2 : ℤ) : ℝ)| := by
    rw [h2]; push_cast; rfl
  push_cast at e1 e2
  rw [e1, e2, sq_abs, sq_abs]
  simp only [vc, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, gval_re,
    gval_im]
  ring

lemma zabs_real (z : ℕ × ℕ) : ((zabs z : ℕ) : ℝ) = |((zval z : ℤ) : ℝ)| := by
  have h := zabs_eq z
  have : ((zabs z : ℤ) : ℝ) = ((|zval z| : ℤ) : ℝ) := by rw [h]
  push_cast at this
  exact this

lemma domOK_iff {d : ℕ} (S : ℕ → ℕ → GZ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ i j : Fin d, gval (S i j) = M i j) (i : Fin d) :
    R.domOK S d i ↔
      ∑ j, (if i = j then 0 else |(M i j).re| + |(M i j).im|) ≤ (R.T : ℝ) - (M i i).re := by
  unfold domOK
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [nsum_eq, Nat.cast_sum, Finset.sum_range]
  have hre : ∀ i j : Fin d, (M i j).re = (zval (S i j).1 : ℝ) := fun i j => by
    rw [← hS, gval_re]
  have him : ∀ i j : Fin d, (M i j).im = (zval (S i j).2 : ℝ) := fun i j => by
    rw [← hS, gval_im]
  have hsum : ∑ j : Fin d, (((if (i : ℕ) = j then 0 else zabs (S i j).1 + zabs (S i j).2 : ℕ))
      : ℝ) = ∑ j, (if i = j then 0 else |(M i j).re| + |(M i j).im|) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [this, hij, if_false]
      push_cast
      rw [zabs_real, zabs_real, hre, him]
  rw [hsum, hre]
  simp only [zval]
  push_cast
  constructor <;> intro h <;> linarith

lemma gval_SA (x : Fin C.nX) (i j : Fin R.dA) :
    gval (R.SA C x i j) = (∑ a, (R.Kc C x a)ᴴ * R.Kc C x a) i j := by
  simp only [SA, gval_gsum, Finset.sum_range, Matrix.sum_apply, gval_P]

lemma gval_SB (y : Fin C.nY) (i j : Fin R.dB) :
    gval (R.SB C y i j) = (∑ b, (R.Lc C y b)ᴴ * R.Lc C y b) i j := by
  simp only [SB, gval_gsum, Finset.sum_range, Matrix.sum_apply, gval_Q]

lemma nsum_eq_zero_iff (n : ℕ) (f : ℕ → ℕ) : nsum n f = 0 ↔ ∀ i : Fin n, f i = 0 := by
  rw [nsum_eq, Finset.sum_range, Finset.sum_eq_zero_iff]
  simp

lemma badA_iff : R.badA C = 0 ↔ ∀ x : Fin C.nX, ∀ i : Fin R.dA,
    ∑ j, (if i = j then 0 else |((∑ a, (R.Kc C x a)ᴴ * R.Kc C x a) i j).re| +
      |((∑ a, (R.Kc C x a)ᴴ * R.Kc C x a) i j).im|) ≤
      (R.T : ℝ) - ((∑ a, (R.Kc C x a)ᴴ * R.Kc C x a) i i).re := by
  simp only [badA, nsum_eq_zero_iff, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
  refine forall_congr' fun x => forall_congr' fun i => ?_
  exact R.domOK_iff _ _ (R.gval_SA C x) i

lemma badB_iff : R.badB C = 0 ↔ ∀ y : Fin C.nY, ∀ i : Fin R.dB,
    ∑ j, (if i = j then 0 else |((∑ b, (R.Lc C y b)ᴴ * R.Lc C y b) i j).re| +
      |((∑ b, (R.Lc C y b)ᴴ * R.Lc C y b) i j).im|) ≤
      (R.T : ℝ) - ((∑ b, (R.Lc C y b)ᴴ * R.Lc C y b) i i).re := by
  simp only [badB, nsum_eq_zero_iff, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
  refine forall_congr' fun y => forall_congr' fun i => ?_
  exact R.domOK_iff _ _ (R.gval_SB C y) i

/-- The raw checker accepts exactly when the decoded complex data are good. -/
theorem ok_iff (a b : ℕ) : R.ok C a b ↔
    RealGood C.toGame ((a : ℝ) / (b + 1)) (R.T : ℝ) (R.Kc C) (R.Lc C) R.vc := by
  unfold ok RealGood
  rw [R.badA_iff, R.badB_iff, ← R.vv_eq, ← total_eq, ← R.num_eq]
  have hden : 0 < R.den C ↔ 0 < (R.T : ℝ) ∧ 0 < (R.vv : ℝ) ∧ 0 < (total C : ℝ) := by
    simp only [den, Nat.cast_pos, CanonicallyOrderedAdd.mul_pos, and_self, and_assoc]
  have hlt : ∀ D : ℝ, 0 < D → (D = (R.den C : ℝ)) →
      (a * R.den C + (b + 1) * (R.num C).2 < (b + 1) * (R.num C).1 ↔
        (a : ℝ) / (b + 1) < (zval (R.num C) : ℝ) / D) := by
    intro D hD hDe
    rw [div_lt_div_iff₀ (by positivity) hD, ← Nat.cast_lt (α := ℝ), hDe]
    simp only [zval]
    push_cast
    constructor <;> intro h <;> linarith
  rw [hden]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hA, hB, h⟩
    refine ⟨h1, h2, h3, hA, hB, ?_⟩
    exact (hlt _ (by positivity) (by simp [den])).mp h
  · rintro ⟨h1, h2, h3, hA, hB, h⟩
    refine ⟨⟨h1, h2, h3⟩, hA, hB, ?_⟩
    exact (hlt _ (by positivity) (by simp [den])).mpr h

end Raw

end Semidecide
end MIPStar
