import LeanMipstar.Machine.Poly.ListNat

/-!
# Right folds and primitive recursion with a unary counter

* `PolyTime.listFoldr`, `PolyTime.listFoldrAdd`: `List.foldr` with the same size hypotheses as
  `PolyTime.foldl` / `PolyTime.foldl_add` (for `foldr`, prefixes of the reversed list).
* `PolyTime.natRecUnary`: `Nat.rec` run `(n a).length` times, the step seeing the counter.
-/

namespace MIPStar

namespace Machine

open Function

theorem natPoly_foldl_range_rec {δ : Type*} (init : δ) (step : ℕ → δ → δ) (m : ℕ) :
    (List.range m).foldl (fun s k => step k s) init =
      Nat.rec (motive := fun _ => δ) init (fun k s => step k s) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, ih]; rfl

section poly

variable {α γ δ : Type*} [DEnc α] [DEnc γ] [DEnc δ]

/-- **Right fold**; the size hypothesis bounds the states along the (reversed) run. -/
theorem PolyTime.listFoldr {l : α → List γ} {init : α → δ} {step : α × (γ × δ) → δ}
    (hl : PolyTime l) (hi : PolyTime init) (hs : PolyTime step)
    (hb : ∃ c, ∀ a, ∀ i ≤ (l a).length,
      dsize (((l a).reverse.take i).foldl (fun s g => step (a, (g, s))) (init a)) ≤
        c * (dsize a + 1) ^ c) :
    PolyTime fun a => (l a).foldr (fun g s => step (a, (g, s))) (init a) := by
  refine (PolyTime.foldl (step := fun q : α × (δ × γ) => step (q.1, (q.2.2, q.2.1)))
    hl.listReverse hi (hs.comp (PolyTime.fst.pair ((PolyTime.snd.comp PolyTime.snd).pair
      (PolyTime.fst.comp PolyTime.snd)))) ?_).congr fun a => ?_
  · obtain ⟨c, hc⟩ := hb
    exact ⟨c, fun a i hi => hc a i (by simpa using hi)⟩
  · rw [List.foldr_eq_foldl_reverse]

/-- **Right fold** with additive state growth (as `PolyTime.foldl_add`). -/
theorem PolyTime.listFoldrAdd {l : α → List γ} {init : α → δ} {step : α × (γ × δ) → δ}
    {B : α → ℕ} (hl : PolyTime l) (hi : PolyTime init) (hs : PolyTime step) (hB : PolyBound B)
    (hg : ∀ a s g, g ∈ l a → dsize (step (a, (g, s))) ≤ dsize s + B a) :
    PolyTime fun a => (l a).foldr (fun g s => step (a, (g, s))) (init a) :=
  (PolyTime.foldl_add (step := fun q : α × (δ × γ) => step (q.1, (q.2.2, q.2.1)))
    hl.listReverse hi (hs.comp (PolyTime.fst.pair ((PolyTime.snd.comp PolyTime.snd).pair
      (PolyTime.fst.comp PolyTime.snd)))) hB
    fun a s g hg' => hg a s g (List.mem_reverse.1 hg')).congr fun a => by
    rw [List.foldr_eq_foldl_reverse]

/-- **Primitive recursion** `Nat.rec` with a unary count; the step sees the (binary) counter.
All intermediate values must be polynomially bounded. -/
theorem PolyTime.natRecUnary {n : α → List γ} {init : α → δ} {step : α × (ℕ × δ) → δ}
    (hn : PolyTime n) (hi : PolyTime init) (hs : PolyTime step)
    (hb : ∃ c, ∀ a, ∀ i ≤ (n a).length,
      dsize (Nat.rec (motive := fun _ => δ) (init a) (fun k s => step (a, (k, s))) i) ≤
        c * (dsize a + 1) ^ c) :
    PolyTime fun a =>
      Nat.rec (motive := fun _ => δ) (init a) (fun k s => step (a, (k, s))) (n a).length := by
  refine (PolyTime.foldl (step := fun q : α × (δ × ℕ) => step (q.1, (q.2.2, q.2.1)))
    (PolyTime.listRange hn) hi (hs.comp (PolyTime.fst.pair ((PolyTime.snd.comp
      PolyTime.snd).pair (PolyTime.fst.comp PolyTime.snd)))) ?_).congr fun a => ?_
  · obtain ⟨c, hc⟩ := hb
    refine ⟨c, fun a i hi => ?_⟩
    rw [List.length_range] at hi
    change dsize ((List.take i (List.range (n a).length)).foldl
      (fun s k => step (a, (k, s))) (init a)) ≤ _
    rw [List.take_range, min_eq_left hi, natPoly_foldl_range_rec]
    exact hc a i hi
  · change toDat ((List.range (n a).length).foldl (fun s k => step (a, (k, s))) (init a)) = _
    rw [natPoly_foldl_range_rec]

end poly

end Machine

end MIPStar
