import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Game.Basic
import LeanMipstar.Semidecide.Cert
import LeanMipstar.Semidecide.Check

/-!
# Soundness and encoding of witnesses

* `RealGood.lt_qValue`: data satisfying the real conditions certify `c < ω*`.
* `exists_check_of_realGood`: Gaussian-integer data satisfying the real conditions are encoded by
  some witness list accepted by `check`.
-/

open scoped Kronecker ComplexOrder
open Matrix

namespace MIPStar
namespace Semidecide

section Sound

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

lemma posSemidef_of_dom {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ) (hS : S.IsHermitian) (T : ℝ)
    (h : ∀ i, ∑ j, (if i = j then 0 else |(S i j).re| + |(S i j).im|) ≤ T - (S i i).re) :
    ((T : ℂ) • 1 - S).PosSemidef := by
  have hT : ((T : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    simp [IsHermitian, conjTranspose_smul]
  refine posSemidef_of_diagDom _ (hT.sub hS) fun i => ?_
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_of_le_of_eq (h i) ?_)
  · by_cases hij : i = j
    · simp [hij]
    · simp only [hij, if_false, sub_apply, smul_apply, one_apply_ne hij, smul_zero, zero_sub,
        norm_neg]
      exact Complex.norm_le_abs_re_add_abs_im _
  · simp [sub_apply, smul_apply]

/-- **Soundness**: the real conditions certify a lower bound on the entangled value. -/
theorem RealGood.lt_qValue {G : Game X Y A B} {c : ℝ} {dA dB : ℕ} {T : ℝ}
    {K : X → A → Matrix (Fin dA) (Fin dA) ℂ} {L : Y → B → Matrix (Fin dB) (Fin dB) ℂ}
    {v : Fin dA × Fin dB → ℂ} (h : RealGood G c T K L v) : c < G.qValue := by
  obtain ⟨hT, hv, -, hA, hB, hc⟩ := h
  have hPA : ∀ x a, ((K x a)ᴴ * K x a).PosSemidef := fun x a =>
    posSemidef_conjTranspose_mul_self _
  have hPB : ∀ y b, ((L y b)ᴴ * L y b).PosSemidef := fun y b =>
    posSemidef_conjTranspose_mul_self _
  refine lt_of_lt_of_le hc (certNum_div_le_qValue G _ _ v T T hT hT hPA hPB ?_ ?_ hv)
  · intro x
    exact posSemidef_of_dom _ (posSemidef_sum _ fun a _ => hPA x a).isHermitian T (hA x)
  · intro y
    exact posSemidef_of_dom _ (posSemidef_sum _ fun b _ => hPB y b).isHermitian T (hB y)

end Sound

/-! ### Encoding -/

/-- Encode an integer as a pair of naturals. -/
def zenc (n : ℤ) : ℕ × ℕ := (n.toNat, (-n).toNat)

lemma zval_zenc (n : ℤ) : zval (zenc n) = n := Int.toNat_sub_toNat_neg n

/-- Encode a complex number with integral parts as a Gaussian integer. -/
noncomputable def genc (z : ℂ) : GZ := (zenc ⌊z.re⌋, zenc ⌊z.im⌋)

/-- A complex number is a Gaussian integer. -/
def IsGI (z : ℂ) : Prop := ∃ p q : ℤ, z = ⟨p, q⟩

lemma gval_genc {z : ℂ} (hz : IsGI z) : gval (genc z) = z := by
  obtain ⟨p, q, rfl⟩ := hz
  apply Complex.ext <;> simp [gval, genc, zval_zenc]

/-- Select a component of a Gaussian integer. -/
def comp (g : GZ) (t : ℕ) : ℕ :=
  if t = 0 then g.1.1 else if t = 1 then g.1.2 else if t = 2 then g.2.1 else g.2.2

lemma gent_mk (E : ℕ → GZ) (M : ℕ) (l : List ℕ) (hl : l = (List.range M).map
    (fun k => comp (E (k / 4)) (k % 4))) (d1 d2 d3 key : ℕ) (hk : 4 * key + 3 < M) :
    gent (d1 :: d2 :: d3 :: l) key = E key := by
  have h : ∀ t < 4, ent (d1 :: d2 :: d3 :: l) (4 * key + t) = comp (E key) t := by
    intro t ht
    have e : ∀ m, (d1 :: d2 :: d3 :: l).getD (m + 3) 0 = l.getD m 0 := fun m => rfl
    simp only [ent]
    rw [e, hl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : 4 * key + t < M), Option.map_some, Option.getD_some]
    congr 2 <;> omega
  simp only [gent]
  rw [show 4 * key = 4 * key + 0 by rfl, h 0 (by omega), h 1 (by omega), h 2 (by omega),
    h 3 (by omega)]
  simp [comp]

section Encode

variable (C : CGame) {dA dB : ℕ} (K : Fin C.nX → Fin C.nA → Matrix (Fin dA) (Fin dA) ℂ)
  (L : Fin C.nY → Fin C.nB → Matrix (Fin dB) (Fin dB) ℂ) (v : Fin dA × Fin dB → ℂ)

/-- The Gaussian integer stored at a key, for given data. -/
noncomputable def encE (key : ℕ) : GZ :=
  let t := Nat.unpair key
  let r1 := Nat.unpair t.2
  let r2 := Nat.unpair r1.2
  let r3 := Nat.unpair r2.2
  if t.1 = 0 then
    if h : r1.1 < C.nX ∧ r2.1 < C.nA ∧ r3.1 < dA ∧ r3.2 < dA then
      genc (K ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ ⟨_, h.2.2.2⟩) else ((0, 0), (0, 0))
  else if t.1 = 1 then
    if h : r1.1 < C.nY ∧ r2.1 < C.nB ∧ r3.1 < dB ∧ r3.2 < dB then
      genc (L ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩ ⟨_, h.2.2.2⟩) else ((0, 0), (0, 0))
  else
    if h : r1.1 < dA ∧ r1.2 < dB then genc (v (⟨_, h.1⟩, ⟨_, h.2⟩)) else ((0, 0), (0, 0))

lemma encE_K (x : Fin C.nX) (a : Fin C.nA) (r i : Fin dA) :
    encE C K L v (keyK x a r i) = genc (K x a r i) := by
  unfold encE keyK
  simp only [Nat.unpair_pair]
  rw [if_pos trivial, dif_pos ⟨x.2, a.2, r.2, i.2⟩]

lemma encE_L (y : Fin C.nY) (b : Fin C.nB) (s j : Fin dB) :
    encE C K L v (keyL y b s j) = genc (L y b s j) := by
  unfold encE keyL
  simp only [Nat.unpair_pair]
  rw [if_neg one_ne_zero, dif_pos ⟨y.2, b.2, s.2, j.2⟩, if_pos trivial]

lemma encE_v (i : Fin dA) (j : Fin dB) :
    encE C K L v (keyV i j) = genc (v (i, j)) := by
  unfold encE keyV
  simp only [Nat.unpair_pair]
  simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  rw [dif_pos ⟨i.2, j.2⟩]

/-- A bound on all keys in use. -/
def keyBound : ℕ :=
  (Finset.univ : Finset (Fin C.nX × Fin C.nA × Fin dA × Fin dA)).sup
      (fun p => keyK p.1 p.2.1 p.2.2.1 p.2.2.2) +
  (Finset.univ : Finset (Fin C.nY × Fin C.nB × Fin dB × Fin dB)).sup
      (fun p => keyL p.1 p.2.1 p.2.2.1 p.2.2.2) +
  (Finset.univ : Finset (Fin dA × Fin dB)).sup (fun p => keyV p.1 p.2)

/-- The witness encoding the data. -/
noncomputable def encode (T : ℕ) : List ℕ :=
  dA :: dB :: T :: (List.range (4 * keyBound C (dA := dA) (dB := dB) + 4)).map
    (fun k => comp (encE C K L v (k / 4)) (k % 4))

theorem exists_check_of_realGood (a b T : ℕ)
    (hK : ∀ x a r i, IsGI (K x a r i)) (hL : ∀ y b s j, IsGI (L y b s j)) (hv : ∀ p, IsGI (v p))
    (h : RealGood C.toGame ((a : ℝ) / (b + 1)) (T : ℝ) K L v) :
    ∃ w, check C a b w = true := by
  refine ⟨encode C K L v T, ?_⟩
  set R := decode (encode C K L v T) with hR
  have hgent : ∀ key, key ≤ keyBound C (dA := dA) (dB := dB) →
      gent (encode C K L v T) key = encE C K L v key := fun key hk =>
    gent_mk _ _ _ rfl _ _ _ _ (by omega)
  have hRK : R.Kc C = K := by
    funext x a r i
    show gval (gent _ (keyK x a r i)) = _
    rw [hgent, encE_K, gval_genc (hK x a r i)]
    refine le_trans ?_ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact Finset.le_sup (f := fun p : Fin C.nX × Fin C.nA × Fin dA × Fin dA =>
      keyK p.1 p.2.1 p.2.2.1 p.2.2.2) (Finset.mem_univ (x, a, r, i))
  have hRL : R.Lc C = L := by
    funext y b s j
    show gval (gent _ (keyL y b s j)) = _
    rw [hgent, encE_L, gval_genc (hL y b s j)]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Finset.le_sup (f := fun p : Fin C.nY × Fin C.nB × Fin dB × Fin dB =>
      keyL p.1 p.2.1 p.2.2.1 p.2.2.2) (Finset.mem_univ (y, b, s, j))
  have hRv : R.vc = v := by
    funext p
    show gval (gent _ (keyV p.1 p.2)) = _
    rw [hgent, encE_v, Prod.mk.eta, gval_genc (hv p)]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Finset.le_sup (f := fun p : Fin dA × Fin dB => keyV p.1 p.2) (Finset.mem_univ p)
  unfold check
  rw [decide_eq_true_iff, Raw.ok_iff, hRK, hRL, hRv]
  exact h

end Encode

end Semidecide
end MIPStar
