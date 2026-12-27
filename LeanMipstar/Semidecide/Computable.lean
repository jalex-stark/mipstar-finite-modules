import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Semidecide.Check

/-!
# The checker is primitive recursive

Compositional `Primrec` lemmas for the integer and Gaussian-integer arithmetic of `Check`, the
fields of a `CGame`, and the derived quantities of a decoded witness; the conclusion is
`check_primrec`.
-/

open Primrec

namespace MIPStar
namespace Semidecide
namespace PR

variable {α : Type*} [Primcodable α]

lemma nsum' {n : α → ℕ} {f : α × ℕ → ℕ} (hn : Primrec n) (hf : Primrec f) :
    Primrec fun p => nsum (n p) fun i => f (p, i) :=
  (list_foldl (list_range.comp hn) (const 0)
    (nat_add.comp (fst.comp snd) (hf.comp (Primrec.pair fst (snd.comp snd)))).to₂).of_eq
    fun _ => rfl

lemma zadd' {f g : α → ℕ × ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun p => zadd (f p) (g p) :=
  ((nat_add.comp (fst.comp hf) (fst.comp hg)).pair
    (nat_add.comp (snd.comp hf) (snd.comp hg))).of_eq fun _ => rfl

lemma zmul' {f g : α → ℕ × ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun p => zmul (f p) (g p) :=
  ((nat_add.comp (nat_mul.comp (fst.comp hf) (fst.comp hg))
      (nat_mul.comp (snd.comp hf) (snd.comp hg))).pair
    (nat_add.comp (nat_mul.comp (fst.comp hf) (snd.comp hg))
      (nat_mul.comp (snd.comp hf) (fst.comp hg)))).of_eq fun _ => rfl

lemma zneg' {f : α → ℕ × ℕ} (hf : Primrec f) : Primrec fun p => zneg (f p) :=
  ((snd.comp hf).pair (fst.comp hf)).of_eq fun _ => rfl

lemma zabs' {f : α → ℕ × ℕ} (hf : Primrec f) : Primrec fun p => zabs (f p) :=
  (nat_add.comp (nat_sub.comp (fst.comp hf) (snd.comp hf))
    (nat_sub.comp (snd.comp hf) (fst.comp hf))).of_eq fun _ => rfl

lemma zsum' {n : α → ℕ} {f : α × ℕ → ℕ × ℕ} (hn : Primrec n) (hf : Primrec f) :
    Primrec fun p => zsum (n p) fun i => f (p, i) :=
  ((nsum' hn (fst.comp hf)).pair (nsum' hn (snd.comp hf))).of_eq fun _ => rfl

lemma gadd' {f g : α → GZ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun p => gadd (f p) (g p) :=
  ((zadd' (fst.comp hf) (fst.comp hg)).pair (zadd' (snd.comp hf) (snd.comp hg))).of_eq
    fun _ => rfl

lemma gmul' {f g : α → GZ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun p => gmul (f p) (g p) :=
  ((zadd' (zmul' (fst.comp hf) (fst.comp hg)) (zneg' (zmul' (snd.comp hf) (snd.comp hg)))).pair
    (zadd' (zmul' (fst.comp hf) (snd.comp hg)) (zmul' (snd.comp hf) (fst.comp hg)))).of_eq
    fun _ => rfl

lemma gconj' {f : α → GZ} (hf : Primrec f) : Primrec fun p => gconj (f p) :=
  ((fst.comp hf).pair (zneg' (snd.comp hf))).of_eq fun _ => rfl

lemma gsum' {n : α → ℕ} {f : α × ℕ → GZ} (hn : Primrec n) (hf : Primrec f) :
    Primrec fun p => gsum (n p) fun i => f (p, i) :=
  ((zsum' hn (fst.comp hf)).pair (zsum' hn (snd.comp hf))).of_eq fun _ => rfl

lemma ent' {w : α → List ℕ} {k : α → ℕ} (hw : Primrec w) (hk : Primrec k) :
    Primrec fun p => ent (w p) (k p) :=
  ((list_getD 0).comp hw (nat_add.comp hk (const 3))).of_eq fun _ => rfl

lemma gent' {w : α → List ℕ} {k : α → ℕ} (hw : Primrec w) (hk : Primrec k) :
    Primrec fun p => gent (w p) (k p) := by
  have h : ∀ t : ℕ, Primrec fun p => ent (w p) (4 * k p + t) := fun t =>
    ent' hw (nat_add.comp (nat_mul.comp (const 4) hk) (const t))
  exact (((h 0).pair (h 1)).pair ((h 2).pair (h 3))).of_eq fun _ => rfl

lemma pair4 {x a r i : α → ℕ} (c : ℕ) (hx : Primrec x) (ha : Primrec a) (hr : Primrec r)
    (hi : Primrec i) :
    Primrec fun p => Nat.pair c (Nat.pair (x p) (Nat.pair (a p) (Nat.pair (r p) (i p)))) :=
  Primrec₂.natPair.comp (const c) (Primrec₂.natPair.comp hx
    (Primrec₂.natPair.comp ha (Primrec₂.natPair.comp hr hi)))

lemma dA' {w : α → List ℕ} (hw : Primrec w) : Primrec fun p => (decode (w p)).dA :=
  ((list_getD 0).comp hw (const 0)).of_eq fun _ => rfl

lemma dB' {w : α → List ℕ} (hw : Primrec w) : Primrec fun p => (decode (w p)).dB :=
  ((list_getD 0).comp hw (const 1)).of_eq fun _ => rfl

lemma T' {w : α → List ℕ} (hw : Primrec w) : Primrec fun p => (decode (w p)).T :=
  ((list_getD 0).comp hw (const 2)).of_eq fun _ => rfl

lemma K' {w : α → List ℕ} {x a r i : α → ℕ} (hw : Primrec w) (hx : Primrec x) (ha : Primrec a)
    (hr : Primrec r) (hi : Primrec i) :
    Primrec fun p => (decode (w p)).K (x p) (a p) (r p) (i p) :=
  (gent' hw (pair4 0 hx ha hr hi)).of_eq fun _ => rfl

lemma L' {w : α → List ℕ} {x a r i : α → ℕ} (hw : Primrec w) (hx : Primrec x) (ha : Primrec a)
    (hr : Primrec r) (hi : Primrec i) :
    Primrec fun p => (decode (w p)).L (x p) (a p) (r p) (i p) :=
  (gent' hw (pair4 1 hx ha hr hi)).of_eq fun _ => rfl

lemma v' {w : α → List ℕ} {i j : α → ℕ} (hw : Primrec w) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun p => (decode (w p)).v (i p) (j p) :=
  (gent' hw (Primrec₂.natPair.comp (const 2) (Primrec₂.natPair.comp hi hj))).of_eq fun _ => rfl

lemma P' {w : α → List ℕ} {x a i k : α → ℕ} (hw : Primrec w) (hx : Primrec x) (ha : Primrec a)
    (hi : Primrec i) (hk : Primrec k) :
    Primrec fun p => (decode (w p)).P (x p) (a p) (i p) (k p) :=
  (gsum' (dA' hw) (gmul' (gconj' (K' (hw.comp fst) (hx.comp fst) (ha.comp fst) snd
    (hi.comp fst))) (K' (hw.comp fst) (hx.comp fst) (ha.comp fst) snd (hk.comp fst)))).of_eq
    fun _ => rfl

lemma Q' {w : α → List ℕ} {x a i k : α → ℕ} (hw : Primrec w) (hx : Primrec x) (ha : Primrec a)
    (hi : Primrec i) (hk : Primrec k) :
    Primrec fun p => (decode (w p)).Q (x p) (a p) (i p) (k p) :=
  (gsum' (dB' hw) (gmul' (gconj' (L' (hw.comp fst) (hx.comp fst) (ha.comp fst) snd
    (hi.comp fst))) (L' (hw.comp fst) (hx.comp fst) (ha.comp fst) snd (hk.comp fst)))).of_eq
    fun _ => rfl

section Game

lemma cg : Primrec (CGame.equivProd : CGame → _) := Primrec.of_equiv

variable {C : α → CGame} (hC : Primrec C)
include hC

lemma nX' : Primrec fun p => (C p).nX := (fst.comp (cg.comp hC)).of_eq fun _ => rfl
lemma nY' : Primrec fun p => (C p).nY := (fst.comp (snd.comp (cg.comp hC))).of_eq fun _ => rfl
lemma nA' : Primrec fun p => (C p).nA :=
  (fst.comp (snd.comp (snd.comp (cg.comp hC)))).of_eq fun _ => rfl
lemma nB' : Primrec fun p => (C p).nB :=
  (fst.comp (snd.comp (snd.comp (snd.comp (cg.comp hC))))).of_eq fun _ => rfl
lemma weights' : Primrec fun p => (C p).weights :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (cg.comp hC)))))).of_eq fun _ => rfl
lemma wins' : Primrec fun p => (C p).wins :=
  (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (cg.comp hC)))))).of_eq fun _ => rfl

omit hC in
lemma weight_eq (C : CGame) (x y : ℕ) : C.weight x y =
    C.weights.foldl (fun s e => s + if e.1 = x ∧ e.2.1 = y then e.2.2 else 0) 0 := by
  unfold CGame.weight
  generalize C.weights = l
  suffices h : ∀ s, l.foldl (fun s e => s + if e.1 = x ∧ e.2.1 = y then e.2.2 else 0) s =
      s + ((l.filter fun e => e.1 = x ∧ e.2.1 = y).map fun e => e.2.2).sum by
    rw [h]; simp
  induction l with
  | nil => simp
  | cons e l ih =>
    intro s
    rw [List.foldl_cons, ih]
    by_cases he : e.1 = x ∧ e.2.1 = y
    · simp [List.filter_cons, he]; ring
    · simp [List.filter_cons, he]

lemma weight' {x y : α → ℕ} (hx : Primrec x) (hy : Primrec y) :
    Primrec fun p => (C p).weight (x p) (y p) := by
  have hpred : PrimrecPred fun q : α × ((ℕ × ℕ × ℕ)) => q.2.1 = x q.1 ∧ q.2.2.1 = y q.1 :=
    PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (hx.comp fst))
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (hy.comp fst))
  have h := list_foldl (weights' hC) (const 0)
    (nat_add.comp (fst.comp snd) (Primrec.ite (hpred.comp (Primrec.pair fst (snd.comp snd)))
      (snd.comp (snd.comp (snd.comp snd))) (const 0))).to₂
  exact h.of_eq fun p => by rw [weight_eq]

lemma mem_wins' {x y a b : α → ℕ} (hx : Primrec x) (hy : Primrec y) (ha : Primrec a)
    (hb : Primrec b) : PrimrecPred fun p => (x p, y p, a p, b p) ∈ (C p).wins :=
  ((PrimrecRel.exists_mem_list Primrec.eq).comp (wins' hC)
    (hx.pair (hy.pair (ha.pair hb)))).of_eq fun _ => by simp

end Game

section RawPR

variable {w : α → List ℕ} (hw : Primrec w)
include hw

lemma pvC' {x y a b : α → ℕ} (hx : Primrec x) (hy : Primrec y) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun p => (decode (w p)).pvC (x p) (y p) (a p) (b p) := by
  have b4 : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have hj : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 := snd.comp (fst.comp fst)
  have hk : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.2 := snd.comp fst
  have hl : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.2 := snd
  have hw4 := hw.comp b4
  have inner := gmul' (gconj' (v' hw4 hi hj)) (gmul' (gmul'
    (P' hw4 (hx.comp b4) (ha.comp b4) hi hk) (Q' hw4 (hy.comp b4) (hb.comp b4) hj hl))
    (v' hw4 hk hl))
  exact (gsum' (dA' hw) (gsum' (dB' (hw.comp fst)) (gsum' (dA' (hw.comp (fst.comp fst)))
    (gsum' (dB' (hw.comp (fst.comp (fst.comp fst)))) inner)))).of_eq fun _ => rfl

variable {C : α → CGame} (hC : Primrec C)
include hC

lemma winZ' {x y a b : α → ℕ} (hx : Primrec x) (hy : Primrec y) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun p => (decode (w p)).winZ (C p) (x p) (y p) (a p) (b p) :=
  (Primrec.ite (mem_wins' hC hx hy ha hb) (fst.comp (pvC' hw hx hy ha hb))
    (const (0, 0))).of_eq fun _ => rfl

lemma num' : Primrec fun p => (decode (w p)).num (C p) := by
  have b4 : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  have hx : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have hy : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 := snd.comp (fst.comp fst)
  have ha : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.1.2 := snd.comp fst
  have hb : Primrec fun q : (((α × ℕ) × ℕ) × ℕ) × ℕ => q.2 := snd
  have inner := winZ' (hw.comp b4) (hC.comp b4) hx hy ha hb
  have b2 : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := fst.comp fst
  have hab := zsum' (nA' (hC.comp b2)) (zsum' (nB' (hC.comp (b2.comp fst))) inner)
  have hwt := weight' (hC.comp b2) (snd.comp fst) snd
  exact (zsum' (nX' hC) (zsum' (nY' (hC.comp fst)) (zmul' (hwt.pair (const 0)) hab))).of_eq
    fun _ => rfl

omit hw in
lemma total' : Primrec fun p => Raw.total (C p) :=
  (nsum' (nX' hC) (nsum' (nY' (hC.comp fst))
    (weight' (hC.comp (fst.comp fst)) (snd.comp fst) snd))).of_eq fun _ => rfl

omit hC in
lemma vv' : Primrec fun p => (decode (w p)).vv := by
  have hv := v' (hw.comp (fst.comp fst)) (snd.comp fst) snd
  have h1 := zabs' (fst.comp hv)
  have h2 := zabs' (snd.comp hv)
  exact (nsum' (dA' hw) (nsum' (dB' (hw.comp fst))
    (nat_add.comp (nat_mul.comp h1 h1) (nat_mul.comp h2 h2)))).of_eq fun _ => by
      simp only [Raw.vv, pow_two]

lemma den' : Primrec fun p => (decode (w p)).den (C p) :=
  (nat_mul.comp (nat_mul.comp (nat_mul.comp (T' hw) (T' hw)) (vv' hw)) (total' hC)).of_eq
    fun _ => rfl

lemma SA' {x i j : α → ℕ} (hx : Primrec x) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun p => (decode (w p)).SA (C p) (x p) (i p) (j p) :=
  (gsum' (nA' hC) (P' (hw.comp fst) (hx.comp fst) snd (hi.comp fst) (hj.comp fst))).of_eq
    fun _ => rfl

lemma SB' {x i j : α → ℕ} (hx : Primrec x) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun p => (decode (w p)).SB (C p) (x p) (i p) (j p) :=
  (gsum' (nB' hC) (Q' (hw.comp fst) (hx.comp fst) snd (hi.comp fst) (hj.comp fst))).of_eq
    fun _ => rfl

omit hw hC in
lemma domOK' {R : α → Raw} {S : α → ℕ → ℕ → GZ} {d i : α → ℕ} (hT : Primrec fun p => (R p).T)
    (hS : Primrec fun q : α × ℕ × ℕ => S q.1 q.2.1 q.2.2) (hd : Primrec d) (hi : Primrec i) :
    PrimrecPred fun p => (R p).domOK (S p) (d p) (i p) := by
  have hSj : Primrec fun q : α × ℕ => S q.1 (i q.1) q.2 :=
    hS.comp (fst.pair ((hi.comp fst).pair snd))
  have hsum := nsum' hd (Primrec.ite (Primrec.eq.comp (hi.comp fst) snd) (const 0)
    (nat_add.comp (zabs' (fst.comp hSj)) (zabs' (snd.comp hSj))))
  have hii : Primrec fun p => S p (i p) (i p) := hS.comp (Primrec.id.pair (hi.pair hi))
  exact (Primrec.nat_le.comp (nat_add.comp hsum (fst.comp (fst.comp hii)))
    (nat_add.comp hT (snd.comp (fst.comp hii)))).of_eq fun _ => Iff.rfl

lemma badA' : Primrec fun p => (decode (w p)).badA (C p) := by
  have b2 : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := fst.comp fst
  have hS := SA' (hw.comp (b2.comp fst)) (hC.comp (b2.comp fst)) (snd.comp (fst.comp fst))
    (fst.comp snd) (snd.comp snd)
  have hd := domOK' (R := fun q : (α × ℕ) × ℕ => decode (w q.1.1))
    (S := fun q i j => (decode (w q.1.1)).SA (C q.1.1) q.1.2 i j) (T' (hw.comp b2)) hS
    (dA' (hw.comp b2)) snd
  exact (nsum' (nX' hC) (nsum' (dA' (hw.comp fst)) (Primrec.ite hd (const 0) (const 1)))).of_eq
    fun _ => rfl

lemma badB' : Primrec fun p => (decode (w p)).badB (C p) := by
  have b2 : Primrec fun q : (α × ℕ) × ℕ => q.1.1 := fst.comp fst
  have hS := SB' (hw.comp (b2.comp fst)) (hC.comp (b2.comp fst)) (snd.comp (fst.comp fst))
    (fst.comp snd) (snd.comp snd)
  have hd := domOK' (R := fun q : (α × ℕ) × ℕ => decode (w q.1.1))
    (S := fun q i j => (decode (w q.1.1)).SB (C q.1.1) q.1.2 i j) (T' (hw.comp b2)) hS
    (dB' (hw.comp b2)) snd
  exact (nsum' (nY' hC) (nsum' (dB' (hw.comp fst)) (Primrec.ite hd (const 0) (const 1)))).of_eq
    fun _ => rfl

lemma ok' {a b : α → ℕ} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun p => (decode (w p)).ok (C p) (a p) (b p) := by
  have hden := den' hw hC
  have hnum := num' hw hC
  have hb1 : Primrec fun p => b p + 1 := nat_add.comp hb (const 1)
  exact PrimrecPred.and (Primrec.nat_lt.comp (const 0) hden)
    (PrimrecPred.and (Primrec.eq.comp (badA' hw hC) (const 0))
      (PrimrecPred.and (Primrec.eq.comp (badB' hw hC) (const 0))
        (Primrec.nat_lt.comp (nat_add.comp (nat_mul.comp ha hden)
          (nat_mul.comp hb1 (snd.comp hnum))) (nat_mul.comp hb1 (fst.comp hnum)))))

end RawPR

/-- The checker is primitive recursive. -/
theorem check_primrec :
    Primrec fun q : (CGame × ℕ × ℕ) × List ℕ => check q.1.1 q.1.2.1 q.1.2.2 q.2 :=
  ((ok' snd (fst.comp fst) (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst))).decide).of_eq
    fun _ => rfl


end PR
end Semidecide
end MIPStar
