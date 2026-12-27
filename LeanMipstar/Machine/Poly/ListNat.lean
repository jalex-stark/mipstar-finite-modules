import LeanMipstar.Machine.Poly.NatMul

/-!
# Lists with binary indices

* `PolyTime.listRange`: `List.range` of a unary length; `PolyTime.listEnum` (`List.zipIdx`).
* `PolyTime.listFind?`, `PolyTime.listLookup`.
* Binary indices: `PolyTime.listGet?Nat`, `PolyTime.listGetDNat`, `PolyTime.listSetNat`,
  `PolyTime.listSet` (unary index), `PolyTime.listTakeNat`, `PolyTime.listDropNat`,
  `PolyTime.listReplicateNat` (capped), `PolyTime.natToUnaryCapped`, `PolyTime.natTestBit`.
* `PolyTime.listSum`.
-/

namespace MIPStar

namespace Machine

open Function

/-! ### Pure lemmas -/

theorem natPoly_dsize_range_le (i : ℕ) : dsize (List.range i) ≤ i * (4 * i + 3) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := polyList_dsize_append (List.range i) [i]
    have h2 : dsize i ≤ 4 * i + 1 := natPoly_dsize_le_of_lt i.lt_two_pow_self
    rw [List.range_succ]
    simp only [dsize_listCons, dsize_listNil] at h1
    have : i * (4 * i + 3) + 1 + (4 * i + 1) + 2 ≤ (i + 1) * (4 * (i + 1) + 3) + 1 + 1 := by
      ring_nf; omega
    omega

theorem natPoly_foldl_range {ε : Type*} : ∀ (L : List ε) (k : ℕ),
    L.foldl (fun s _ => s ++ [s.length]) (List.range k) = List.range (k + L.length)
  | [], k => rfl
  | _ :: L, k => by
    rw [List.foldl_cons, List.length_range, ← List.range_succ, natPoly_foldl_range L,
      List.length_cons]
    congr 1; omega

theorem natPoly_find_zipIdx {β : Type*} (x : List β) :
    ∀ (k j : ℕ), ((x.zipIdx k).find? fun p => decide (p.2 = k + j)).map Prod.fst = x[j]? := by
  induction x with
  | nil => intro k j; rfl
  | cons y x ih =>
    intro k j
    rw [List.zipIdx_cons, List.find?_cons]
    cases j with
    | zero => simp
    | succ j =>
      have : decide (k = k + (j + 1)) = false := by simp
      rw [this]; simp only
      rw [show k + (j + 1) = (k + 1) + j by omega, ih]; rfl

theorem natPoly_map_zipIdx_lt {β : Type*} (z : β) (m : ℕ) (x : List β) :
    ∀ k, m < k → (x.zipIdx k).map (fun p => if p.2 = m then z else p.1) = x := by
  induction x with
  | nil => intro k _; rfl
  | cons y x ih =>
    intro k hk
    rw [List.zipIdx_cons, List.map_cons, if_neg (by omega), ih (k + 1) (by omega)]

theorem natPoly_set_zipIdx {β : Type*} (z : β) (x : List β) :
    ∀ (k j : ℕ), (x.zipIdx k).map (fun p => if p.2 = k + j then z else p.1) = x.set j z := by
  induction x with
  | nil => intro k j; rfl
  | cons y x ih =>
    intro k j
    rw [List.zipIdx_cons, List.map_cons]
    cases j with
    | zero =>
      rw [List.set_cons_zero, add_zero, if_pos rfl,
        natPoly_map_zipIdx_lt z k x (k + 1) (by omega)]
    | succ j =>
      rw [List.set_cons_succ, if_neg (by omega), show k + (j + 1) = (k + 1) + j by omega, ih]

theorem natPoly_lookup_eq {β γ : Type*} [DecidableEq β] (k : β) (l : List (β × γ)) :
    l.lookup k = (l.find? fun p => decide (k = p.1)).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.lookup_cons, List.find?_cons]
    by_cases h : k = p.1
    · simp [h]
    · have : (k == p.1) = false := by simpa using h
      simp [this, h, ih]

theorem natPoly_foldl_sum : ∀ (L : List ℕ) (s : ℕ), L.foldl (fun s g => s + g) s = s + L.sum
  | [], s => by simp
  | g :: L, s => by rw [List.foldl_cons, natPoly_foldl_sum L, List.sum_cons]; ring

theorem natPoly_sum_lt : ∀ L : List ℕ, L.sum < 2 ^ dsize L
  | [] => by simp
  | x :: L => by
    have h1 := natPoly_lt_two_pow_dsize x
    have h2 := natPoly_sum_lt L
    have h3 : 2 ^ dsize x ≤ 2 ^ (dsize x + dsize L) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 ^ dsize L ≤ 2 ^ (dsize x + dsize L) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [List.sum_cons, dsize_listCons, pow_succ]; omega

theorem natPoly_length_filter_range (f m : ℕ) :
    ((List.range m).filter fun k => decide (k < f)).length = min f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : m < f
    · simp [h]; omega
    · simp [h]; omega

theorem natPoly_take_min {β : Type*} (l : List β) (n : ℕ) : l.take (min n l.length) = l.take n := by
  rcases le_total n l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_length, List.take_of_length_le h]

theorem natPoly_drop_min {β : Type*} (l : List β) (n : ℕ) : l.drop (min n l.length) = l.drop n := by
  rcases le_total n l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_length, List.drop_of_length_le h]

section poly

variable {α β γ δ : Type*} [DEnc α] [DEnc β] [DEnc γ] [DEnc δ]

/-- `List.range` of a unary length. -/
theorem PolyTime.listRange {n : α → List γ} (hn : PolyTime n) :
    PolyTime fun a => List.range (n a).length := by
  obtain ⟨c, hc⟩ := ((PolyBound.const 7).mul ((hn.sizeBound.add (PolyBound.const 1)).mul
    (hn.sizeBound.add (PolyBound.const 1))))
  refine (PolyTime.foldl (step := fun q : α × (List ℕ × γ) => q.2.1 ++ [q.2.1.length]) hn
    (PolyTime.const (List.range 0)) (PolyTime.listAppend (PolyTime.fst.comp PolyTime.snd)
      (PolyTime.listCons (PolyTime.natOfLength (PolyTime.fst.comp PolyTime.snd))
        PolyTime.listNil)) ⟨c, fun a i hi => ?_⟩).congr fun a => ?_
  · change dsize (((n a).take i).foldl (fun s _ => s ++ [s.length]) (List.range 0)) ≤ _
    rw [natPoly_foldl_range, List.length_take, min_eq_left hi, zero_add]
    refine (natPoly_dsize_range_le i).trans (le_trans ?_ (hc a))
    have := length_lt_dsize (n a)
    have hD : i ≤ dsize (n a) + 1 := by omega
    calc i * (4 * i + 3) + 1 ≤ (dsize (n a) + 1) * (4 * (dsize (n a) + 1) + 3) + 1 := by
          gcongr
      _ ≤ 7 * ((dsize (n a) + 1) * (dsize (n a) + 1)) := by nlinarith
  · change toDat ((n a).foldl (fun s _ => s ++ [s.length]) (List.range 0)) = _
    rw [natPoly_foldl_range, zero_add]

/-- `List.zipIdx` (enumeration with indices starting at `0`). -/
theorem PolyTime.listEnum {l : α → List β} (hl : PolyTime l) :
    PolyTime fun a => (l a).zipIdx :=
  (hl.listZip (PolyTime.listRange hl)).congr fun a => by
    rw [List.zipIdx_eq_zip_range', List.range_eq_range']

/-- `List.find?` with a predicate that may depend on the input. -/
theorem PolyTime.listFind? {l : α → List γ} {p : α × γ → Bool} (hl : PolyTime l)
    (hp : PolyTime p) : PolyTime fun a => (l a).find? fun g => p (a, g) :=
  (PolyTime.listHead? (hl.listFilter hp)).congr fun a => by rw [List.head?_filter]

/-- `List.lookup` (key equality by `DecidableEq`). -/
theorem PolyTime.listLookup [DecidableEq β] {l : α → List (β × γ)} {k : α → β}
    (hl : PolyTime l) (hk : PolyTime k) : PolyTime fun a => (l a).lookup (k a) :=
  (PolyTime.optionMap (f := fun q : α × (β × γ) => q.2.2)
    (hl.listFind? (p := fun q : α × (β × γ) => decide (k q.1 = q.2.1))
      (PolyTime.eq (hk.comp PolyTime.fst) (PolyTime.fst.comp PolyTime.snd)))
    (PolyTime.snd.comp PolyTime.snd)).congr fun a => by rw [natPoly_lookup_eq]

/-- `l[n]?` at a binary index. -/
theorem PolyTime.listGet?Nat {l : α → List β} {n : α → ℕ} (hl : PolyTime l) (hn : PolyTime n) :
    PolyTime fun a => (l a)[n a]? :=
  (PolyTime.optionMap (f := fun q : α × (β × ℕ) => q.2.1)
    ((PolyTime.listEnum hl).listFind? (p := fun q : α × (β × ℕ) => decide (q.2.2 = n q.1))
      (PolyTime.eq (PolyTime.snd.comp PolyTime.snd) (hn.comp PolyTime.fst)))
    (PolyTime.fst.comp PolyTime.snd)).congr fun a => by
    have := natPoly_find_zipIdx (l a) 0 (n a)
    rw [zero_add] at this
    rw [← this]

/-- `List.getD` at a binary index. -/
theorem PolyTime.listGetDNat {l : α → List β} {n : α → ℕ} {d : α → β} (hl : PolyTime l)
    (hn : PolyTime n) (hd : PolyTime d) : PolyTime fun a => (l a).getD (n a) (d a) :=
  (PolyTime.optionGetD (hl.listGet?Nat hn) hd).congr fun a => by
    rw [List.getD_eq_getElem?_getD]

/-- `List.set` at a binary index. -/
theorem PolyTime.listSetNat {l : α → List β} {n : α → ℕ} {x : α → β} (hl : PolyTime l)
    (hn : PolyTime n) (hx : PolyTime x) : PolyTime fun a => (l a).set (n a) (x a) :=
  (PolyTime.listMap (f := fun q : α × (β × ℕ) => if q.2.2 = n q.1 then x q.1 else q.2.1)
    (PolyTime.listEnum hl) (PolyTime.ite
      (PolyTime.eq (PolyTime.snd.comp PolyTime.snd) (hn.comp PolyTime.fst))
      (hx.comp PolyTime.fst) (PolyTime.fst.comp PolyTime.snd))).congr fun a => by
    have := natPoly_set_zipIdx (x a) (l a) 0 (n a)
    simp only [zero_add] at this
    rw [← this]

/-- `List.set` at a unary index. -/
theorem PolyTime.listSet {l : α → List β} {m : α → List γ} {x : α → β} (hl : PolyTime l)
    (hm : PolyTime m) (hx : PolyTime x) : PolyTime fun a => (l a).set (m a).length (x a) :=
  hl.listSetNat (PolyTime.natOfLength hm) hx

/-- `List.sum` of a list of binary numbers. -/
theorem PolyTime.listSum {l : α → List ℕ} (hl : PolyTime l) : PolyTime fun a => (l a).sum := by
  obtain ⟨c, hc⟩ := ((PolyBound.const 4).mul hl.sizeBound).add (PolyBound.const 1)
  refine (PolyTime.foldl (step := fun q : α × (ℕ × ℕ) => q.2.1 + q.2.2) hl (PolyTime.const 0)
    (PolyTime.natAdd (PolyTime.fst.comp PolyTime.snd) (PolyTime.snd.comp PolyTime.snd))
    ⟨c, fun a i _ => ?_⟩).congr fun a => ?_
  · change dsize (((l a).take i).foldl (fun s g => s + g) 0) ≤ _
    rw [natPoly_foldl_sum, zero_add]
    refine (natPoly_dsize_le_of_lt (k := dsize (l a)) ?_).trans (hc a)
    have := List.sum_take_add_sum_drop (l a) i
    have := natPoly_sum_lt (l a)
    omega
  · change toDat ((l a).foldl (fun s g => s + g) 0) = _
    rw [natPoly_foldl_sum, zero_add]

/-- A binary number converted to unary, capped by the length of a unary list. -/
theorem PolyTime.natToUnaryCapped {f : α → ℕ} {cap : α → List γ} (hf : PolyTime f)
    (hcap : PolyTime cap) :
    PolyTime fun a => List.replicate (min (f a) (cap a).length) () :=
  (PolyTime.listMap (f := fun _ : α × ℕ => ())
    ((PolyTime.listRange hcap).listFilter (p := fun q : α × ℕ => decide (q.2 < f q.1))
      (PolyTime.natLt PolyTime.snd (hf.comp PolyTime.fst))) PolyTime.unit).congr fun a => by
    change toDat (List.map (fun _ => ()) _) = _
    rw [List.map_const']
    exact congrArg (fun m => toDat (List.replicate m ()))
      (natPoly_length_filter_range (f a) (cap a).length)

/-- `List.take` with a binary count. -/
theorem PolyTime.listTakeNat {l : α → List β} {n : α → ℕ} (hl : PolyTime l) (hn : PolyTime n) :
    PolyTime fun a => (l a).take (n a) :=
  (hl.listTake (hn.natToUnaryCapped hl)).congr fun a => by
    rw [List.length_replicate, natPoly_take_min]

/-- `List.drop` with a binary count. -/
theorem PolyTime.listDropNat {l : α → List β} {n : α → ℕ} (hl : PolyTime l) (hn : PolyTime n) :
    PolyTime fun a => (l a).drop (n a) :=
  (hl.listDrop (hn.natToUnaryCapped hl)).congr fun a => by
    rw [List.length_replicate, natPoly_drop_min]

/-- `List.replicate` with a binary count, capped by the length of a unary list. -/
theorem PolyTime.listReplicateNat {n : α → ℕ} {cap : α → List γ} {x : α → β} (hn : PolyTime n)
    (hcap : PolyTime cap) (hx : PolyTime x) :
    PolyTime fun a => List.replicate (min (n a) (cap a).length) (x a) :=
  (PolyTime.listReplicate (hn.natToUnaryCapped hcap) hx).congr fun a => by
    rw [List.length_replicate]

/-- `Nat.testBit` at a binary index. -/
theorem PolyTime.natTestBit {f i : α → ℕ} (hf : PolyTime f) (hi : PolyTime i) :
    PolyTime fun a => (f a).testBit (i a) :=
  (PolyTime.listGetDNat hf.natBits hi (PolyTime.const false)).congr fun a => by
    rw [Nat.testBit_eq_inth, ← List.getD_default_eq_getI]; rfl

end poly

end Machine

end MIPStar
