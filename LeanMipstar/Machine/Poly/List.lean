import LeanMipstar.Machine.Poly.Fold

/-!
# Iteration and list recursion

* `PolyTime.foldl_add`: a fold whose step grows the state by a polynomially bounded amount.
* `PolyTime.iterate`: iterate a step a unary number of times.
* List functions: `listReverse`, `listAppend`, `listMap`, `listFilter`, `listLength`,
  `listReplicate`, `listAll`, `listAny`, `listDrop`, `listGetD`, `listGet?`, `listZip`,
  `listTake`, `listFlatten`, `listFlatMap`. Indices and counts are unary (`(n a).length` for a
  polynomial-time `n : α → List γ`).
-/

namespace MIPStar

namespace Machine

open Function Prog

section list

variable {α β γ δ : Type*} [DEnc α] [DEnc β] [DEnc γ] [DEnc δ]

/-- Size of a fold over a prefix when each step adds at most `B`. -/
theorem polyList_dsize_foldl_take_le {ε : Type*} (f : δ → ε → δ) (B : ℕ) :
    ∀ (L : List ε) (s : δ), (∀ s g, g ∈ L → dsize (f s g) ≤ dsize s + B) →
    ∀ i, dsize ((L.take i).foldl f s) ≤ dsize s + i * B
  | [], s, _, i => by simp
  | _ :: _, s, _, 0 => by simp
  | x :: L, s, h, i + 1 => by
    rw [List.take_succ_cons, List.foldl_cons]
    have h1 := polyList_dsize_foldl_take_le f B L (f s x)
      (fun s g hg => h s g (List.mem_cons_of_mem _ hg)) i
    have h2 := h s x (by simp)
    rw [Nat.succ_mul]; omega

/-- **Fold with additive growth.** If each step adds at most `B a` (polynomially bounded) to
the size of the state, the fold is polynomial-time. -/
theorem PolyTime.foldl_add {l : α → List γ} {init : α → δ} {step : α × (δ × γ) → δ}
    {B : α → ℕ} (hl : PolyTime l) (hi : PolyTime init) (hs : PolyTime step) (hB : PolyBound B)
    (hg : ∀ a s g, g ∈ l a → dsize (step (a, (s, g))) ≤ dsize s + B a) :
    PolyTime fun a => (l a).foldl (fun s g => step (a, (s, g))) (init a) := by
  obtain ⟨c, hc⟩ := hi.sizeBound.add (hl.sizeBound.mul hB)
  refine hl.foldl hi hs ⟨c, fun a i hi' => ?_⟩
  have h1 := polyList_dsize_foldl_take_le (fun s g => step (a, (s, g))) (B a) (l a) (init a)
    (fun s g hg' => hg a s g hg') i
  have h2 := length_lt_dsize (l a)
  have h3 : dsize (init a) + dsize (l a) * B a ≤ c * (dsize a + 1) ^ c := hc a
  have h4 : i * B a ≤ dsize (l a) * B a := Nat.mul_le_mul_right _ (by omega)
  omega

/-- A fold ignoring the list elements is an iterate. -/
theorem polyList_foldl_const_eq_iterate {ε : Type*} (h : δ → δ) : ∀ (l : List ε) (s : δ),
    l.foldl (fun s _ => h s) s = h^[l.length] s
  | [], _ => rfl
  | _ :: l, s => by
    rw [List.foldl_cons, polyList_foldl_const_eq_iterate h l, List.length_cons,
      Function.iterate_succ_apply]

/-- **Iteration** a unary number of times (`(n a).length`), with all intermediate states
polynomially bounded. (Generalizes the brief's `n : α → List Unit` to any element type.) -/
theorem PolyTime.iterate {n : α → List γ} {init : α → δ} {step : α × δ → δ}
    (hn : PolyTime n) (hinit : PolyTime init) (hstep : PolyTime step)
    (hbound : ∃ c, ∀ a, ∀ i ≤ (n a).length,
      dsize ((fun s => step (a, s))^[i] (init a)) ≤ c * (dsize a + 1) ^ c) :
    PolyTime fun a => (fun s => step (a, s))^[(n a).length] (init a) := by
  obtain ⟨c, hc⟩ := hbound
  refine (PolyTime.foldl (step := fun p : α × (δ × γ) => step (p.1, p.2.1)) hn hinit
    (hstep.comp (PolyTime.fst.pair (PolyTime.fst.comp PolyTime.snd)))
    ⟨c, fun a i hi => ?_⟩).congr fun a => ?_
  · rw [polyList_foldl_const_eq_iterate (fun s => step (a, s)), List.length_take,
      Nat.min_eq_left hi]
    exact hc a i hi
  · rw [polyList_foldl_const_eq_iterate (fun s => step (a, s))]

/-! ### Reverse, append, map, filter -/

/-- Folding `cons` reverses. -/
theorem polyList_foldl_cons {ε ε' : Type*} (h : ε → ε') : ∀ (l : List ε) (s : List ε'),
    l.foldl (fun acc g => h g :: acc) s = (l.map h).reverse ++ s
  | [], _ => rfl
  | x :: l, s => by simp [polyList_foldl_cons h l]

/-- `List.reverse`. -/
theorem PolyTime.listReverse {l : α → List β} (hl : PolyTime l) :
    PolyTime fun a => (l a).reverse := by
  refine (PolyTime.foldl_add (step := fun p : α × (List β × β) => p.2.2 :: p.2.1)
    (B := fun a => dsize (l a) + 1) hl PolyTime.listNil
    (PolyTime.listCons (PolyTime.snd.comp PolyTime.snd) (PolyTime.fst.comp PolyTime.snd))
    (hl.sizeBound.add (PolyBound.const 1)) fun a s g hg => ?_).congr fun a => ?_
  · have := dsize_lt_of_mem hg
    simp only [dsize_listCons]; omega
  · have := polyList_foldl_cons (fun g : β => g) (l a) []
    simp only [List.map_id', List.append_nil] at this
    rw [this]

/-- `List.append`. -/
theorem PolyTime.listAppend {l₁ l₂ : α → List β} (h₁ : PolyTime l₁) (h₂ : PolyTime l₂) :
    PolyTime fun a => l₁ a ++ l₂ a := by
  refine (PolyTime.foldl_add (step := fun p : α × (List β × β) => p.2.2 :: p.2.1)
    (B := fun a => dsize (l₁ a) + 1) h₁.listReverse h₂
    (PolyTime.listCons (PolyTime.snd.comp PolyTime.snd) (PolyTime.fst.comp PolyTime.snd))
    (h₁.sizeBound.add (PolyBound.const 1)) fun a s g hg => ?_).congr fun a => ?_
  · have := dsize_lt_of_mem (List.mem_reverse.1 hg)
    simp only [dsize_listCons]; omega
  · have := polyList_foldl_cons (fun g : β => g) (l₁ a).reverse (l₂ a)
    simp only [List.map_id', List.reverse_reverse] at this
    rw [this]

/-- `List.map` with a polynomial-time function that may use the input. -/
theorem PolyTime.listMap {l : α → List γ} {f : α × γ → β} (hl : PolyTime l)
    (hf : PolyTime f) : PolyTime fun a => (l a).map fun g => f (a, g) := by
  obtain ⟨c, hc⟩ := hf.sizeBound
  have hB : PolyBound fun a => c * (dsize a + dsize (l a) + 1 + 1) ^ c + 1 :=
    (PolyBound.polyBdd_comp ⟨c, fun _ => le_rfl⟩
      ((PolyBound.dsize.add hl.sizeBound).add (PolyBound.const 1))).add (PolyBound.const 1)
  refine (PolyTime.foldl_add (step := fun p : α × (List β × γ) => f (p.1, p.2.2) :: p.2.1)
    hl PolyTime.listNil
    (PolyTime.listCons (hf.comp (PolyTime.fst.pair (PolyTime.snd.comp PolyTime.snd)))
      (PolyTime.fst.comp PolyTime.snd)) hB fun a s g hg => ?_).listReverse.congr fun a => ?_
  · have h1 := dsize_lt_of_mem hg
    have h2 : dsize (f (a, g)) ≤ c * (dsize (a, g) + 1) ^ c := hc (a, g)
    have h3 : c * (dsize (a, g) + 1) ^ c ≤ c * (dsize a + dsize (l a) + 1 + 1) ^ c :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [dsize_pair]; omega) _)
    dsimp only; simp only [dsize_listCons]; omega
  · rw [polyList_foldl_cons (fun g => f (a, g)), List.append_nil, List.reverse_reverse]

/-- Folding a conditional `cons` filters (in reverse). -/
theorem polyList_foldl_filter {ε : Type*} (p : ε → Bool) : ∀ (l : List ε) (s : List ε),
    l.foldl (fun acc g => cond (p g) (g :: acc) acc) s = (l.filter p).reverse ++ s
  | [], _ => rfl
  | x :: l, s => by
    rw [List.foldl_cons, polyList_foldl_filter p l, List.filter_cons]
    cases p x <;> simp

/-- `List.filter` with a polynomial-time predicate that may use the input. -/
theorem PolyTime.listFilter {l : α → List γ} {p : α × γ → Bool} (hl : PolyTime l)
    (hp : PolyTime p) : PolyTime fun a => (l a).filter fun g => p (a, g) := by
  refine (PolyTime.foldl_add
    (step := fun q : α × (List γ × γ) => bif p (q.1, q.2.2) then q.2.2 :: q.2.1 else q.2.1)
    (B := fun a => dsize (l a) + 1) hl PolyTime.listNil
    (PolyTime.cond (hp.comp (PolyTime.fst.pair (PolyTime.snd.comp PolyTime.snd)))
      (PolyTime.listCons (PolyTime.snd.comp PolyTime.snd) (PolyTime.fst.comp PolyTime.snd))
      (PolyTime.fst.comp PolyTime.snd))
    (hl.sizeBound.add (PolyBound.const 1)) fun a s g hg => ?_).listReverse.congr fun a => ?_
  · have := dsize_lt_of_mem hg
    dsimp only; cases p (a, g) <;> simp only [cond_true, cond_false, dsize_listCons] <;> omega
  · rw [polyList_foldl_filter (fun g => p (a, g)), List.append_nil, List.reverse_reverse]

/-- `List.length`, in unary (a list of units). -/
theorem PolyTime.listLength {l : α → List β} (hl : PolyTime l) :
    PolyTime fun a => List.replicate (l a).length () :=
  (PolyTime.listMap (f := fun _ => ()) hl PolyTime.unit).congr fun a => by
    rw [List.map_const']

/-- `List.replicate` with a unary count. -/
theorem PolyTime.listReplicate {n : α → List γ} {x : α → β} (hn : PolyTime n)
    (hx : PolyTime x) : PolyTime fun a => List.replicate (n a).length (x a) :=
  (PolyTime.listMap (f := fun p => x p.1) hn (hx.comp PolyTime.fst)).congr fun a => by
    show toDat (List.map (fun _ => x a) (n a)) = _
    rw [List.map_const']

/-- Boolean values have size at most `3`. -/
theorem polyList_dsize_bool_le (b : Bool) : dsize b ≤ 3 := by cases b <;> simp

/-- Folding `&&` computes `List.all`. -/
theorem polyList_foldl_and {ε : Type*} (p : ε → Bool) : ∀ (l : List ε) (s : Bool),
    l.foldl (fun b g => b && p g) s = (s && l.all p)
  | [], s => by simp
  | x :: l, s => by
    rw [List.foldl_cons, polyList_foldl_and p l, List.all_cons, Bool.and_assoc]

/-- `List.all` with a polynomial-time predicate that may use the input. -/
theorem PolyTime.listAll {l : α → List γ} {p : α × γ → Bool} (hl : PolyTime l)
    (hp : PolyTime p) : PolyTime fun a => (l a).all fun g => p (a, g) := by
  refine (PolyTime.foldl_add (step := fun q : α × (Bool × γ) => q.2.1 && p (q.1, q.2.2))
    (B := fun _ => 3) hl (PolyTime.const true)
    (PolyTime.and (PolyTime.fst.comp PolyTime.snd)
      (hp.comp (PolyTime.fst.pair (PolyTime.snd.comp PolyTime.snd))))
    (PolyBound.const 3) fun a s g _ => ?_).congr fun a => ?_
  · have := polyList_dsize_bool_le (s && p (a, g)); dsimp only; omega
  · rw [polyList_foldl_and (fun g => p (a, g)), Bool.true_and]

/-- `List.any` with a polynomial-time predicate that may use the input. -/
theorem PolyTime.listAny {l : α → List γ} {p : α × γ → Bool} (hl : PolyTime l)
    (hp : PolyTime p) : PolyTime fun a => (l a).any fun g => p (a, g) :=
  (PolyTime.listAll (p := fun q => !p q) hl hp.not).not.congr fun a => by
    rw [List.not_all_eq_any_not]; simp

/-! ### Unary indexing: drop, getD, get? -/

/-- Iterated `tail` is `drop`. -/
theorem polyList_tail_iterate {ε : Type*} (l : List ε) :
    ∀ k, (fun s : List ε => s.tail)^[k] l = l.drop k
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', polyList_tail_iterate l k, List.tail_drop]

/-- `drop` does not increase size. -/
theorem polyList_dsize_drop_le : ∀ (l : List β) (k : ℕ), dsize (l.drop k) ≤ dsize l
  | [], _ => by simp
  | _ :: _, 0 => le_rfl
  | x :: l, k + 1 => by
    rw [List.drop_succ_cons, dsize_listCons]
    have := polyList_dsize_drop_le l k; omega

/-- `List.drop` by a unary count. -/
theorem PolyTime.listDrop {l : α → List β} {n : α → List γ} (hl : PolyTime l)
    (hn : PolyTime n) : PolyTime fun a => (l a).drop (n a).length := by
  obtain ⟨c, hc⟩ := hl.sizeBound
  refine (PolyTime.iterate (step := fun p : α × List β => p.2.tail) hn hl
    (PolyTime.listTail PolyTime.snd) ⟨c, fun a i _ => ?_⟩).congr fun a => ?_
  · rw [polyList_tail_iterate]
    exact (polyList_dsize_drop_le _ _).trans (hc a)
  · rw [polyList_tail_iterate]

/-- `getD` through `drop`. -/
theorem polyList_getD_eq {ε : Type*} : ∀ (l : List ε) (k : ℕ) (d : ε),
    l.getD k d = (l.drop k).headD d
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | _ :: l, k + 1, d => by simp [polyList_getD_eq l k]

/-- `List.getD` at a unary index. -/
theorem PolyTime.listGetD {l : α → List β} {n : α → List γ} {d : α → β} (hl : PolyTime l)
    (hn : PolyTime n) (hd : PolyTime d) : PolyTime fun a => (l a).getD (n a).length (d a) :=
  (PolyTime.listHeadD (hl.listDrop hn) hd).congr fun a => by rw [polyList_getD_eq]

/-- `List.get?` (`l[k]?`) at a unary index. -/
theorem PolyTime.listGet? {l : α → List β} {n : α → List γ} (hl : PolyTime l)
    (hn : PolyTime n) : PolyTime fun a => (l a)[(n a).length]? :=
  (PolyTime.listHead? (hl.listDrop hn)).congr fun a => by rw [List.head?_drop]

/-! ### Zip, take, flatten -/

/-- The zip step: consume one element of the second list. -/
def polyZipStep {ε ε' : Type*} (g : ε) (q : List ε' × List (ε × ε')) : List ε' × List (ε × ε') :=
  match q.1 with
  | [] => q
  | y :: r => (r, (g, y) :: q.2)

/-- Folding `polyZipStep` zips (in reverse). -/
theorem polyList_foldl_zip {ε ε' : Type*} : ∀ (l : List ε) (r : List ε') (acc : List (ε × ε')),
    l.foldl (fun q g => polyZipStep g q) (r, acc) = (r.drop l.length, (l.zip r).reverse ++ acc)
  | [], _, _ => rfl
  | _ :: _, [], acc => by
    rw [List.foldl_cons]
    show List.foldl _ ([], acc) _ = _
    rw [polyList_foldl_zip]; simp
  | x :: l, y :: r, acc => by
    rw [List.foldl_cons]
    show List.foldl _ (r, (x, y) :: acc) _ = _
    rw [polyList_foldl_zip]; simp

/-- `List.zip`. -/
theorem PolyTime.listZip {l₁ : α → List β} {l₂ : α → List γ} (h₁ : PolyTime l₁)
    (h₂ : PolyTime l₂) : PolyTime fun a => (l₁ a).zip (l₂ a) := by
  have hs : PolyTime fun q : α × ((List γ × List (β × γ)) × β) => polyZipStep q.2.2 q.2.1 :=
    (PolyTime.listCasesOn (l := fun q : α × ((List γ × List (β × γ)) × β) => q.2.1.1)
      (h := fun y => (y.2.2, (y.1.2.2, y.2.1) :: y.1.2.1.2))
      (PolyTime.fst.comp (PolyTime.fst.comp PolyTime.snd)) (PolyTime.fst.comp PolyTime.snd)
      ((PolyTime.snd.comp PolyTime.snd).pair (PolyTime.listCons
        ((PolyTime.snd.comp (PolyTime.snd.comp PolyTime.fst)).pair
          (PolyTime.fst.comp PolyTime.snd))
        (PolyTime.snd.comp (PolyTime.fst.comp (PolyTime.snd.comp PolyTime.fst)))))).congr
      fun q => by
        rcases q with ⟨a, ⟨_ | ⟨y, r⟩, acc⟩, g⟩ <;> rfl
  refine (PolyTime.snd.comp (PolyTime.foldl_add (step := fun q => polyZipStep q.2.2 q.2.1)
    (B := fun a => dsize (l₁ a) + 2) h₁ (h₂.pair PolyTime.listNil) hs
    (h₁.sizeBound.add (PolyBound.const 2)) fun a s g hg => ?_)).listReverse.congr fun a => ?_
  · have := dsize_lt_of_mem hg
    rcases s with ⟨_ | ⟨y, r⟩, acc⟩
    · simp [polyZipStep]
    · simp only [polyZipStep, dsize_pair, dsize_listCons]; omega
  · simp only [polyList_foldl_zip, List.append_nil, List.reverse_reverse]

/-- `take` as the first components of a zip. -/
theorem polyList_map_fst_zip {ε ε' : Type*} : ∀ (l : List ε) (n : List ε'),
    (l.zip n).map Prod.fst = l.take n.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: l, _ :: n => by simp [polyList_map_fst_zip l n]

/-- `List.take` by a unary count. -/
theorem PolyTime.listTake {l : α → List β} {n : α → List γ} (hl : PolyTime l)
    (hn : PolyTime n) : PolyTime fun a => (l a).take (n a).length :=
  (PolyTime.listMap (f := fun p : α × (β × γ) => p.2.1) (hl.listZip hn)
    (PolyTime.fst.comp PolyTime.snd)).congr fun a => by
    rw [← polyList_map_fst_zip]

/-- Folding `append` flattens. -/
theorem polyList_foldl_append {ε : Type*} : ∀ (L : List (List ε)) (s : List ε),
    L.foldl (fun acc g => acc ++ g) s = s ++ L.flatten
  | [], _ => by simp
  | x :: L, s => by simp [polyList_foldl_append L]

/-- Size of an append. -/
theorem polyList_dsize_append : ∀ (s t : List β), dsize (s ++ t) + 1 = dsize s + dsize t
  | [], t => by simp; omega
  | x :: s, t => by
    rw [List.cons_append, dsize_listCons, dsize_listCons]
    have := polyList_dsize_append s t; omega

/-- `List.flatten`. -/
theorem PolyTime.listFlatten {L : α → List (List β)} (hL : PolyTime L) :
    PolyTime fun a => (L a).flatten := by
  refine (PolyTime.foldl_add (step := fun q : α × (List β × List β) => q.2.1 ++ q.2.2)
    (B := fun a => dsize (L a)) hL PolyTime.listNil
    (PolyTime.listAppend (PolyTime.fst.comp PolyTime.snd) (PolyTime.snd.comp PolyTime.snd))
    hL.sizeBound fun a s g hg => ?_).congr fun a => ?_
  · have := dsize_lt_of_mem hg
    have := polyList_dsize_append s g; dsimp only; omega
  · rw [polyList_foldl_append, List.nil_append]

/-- `List.flatMap` with a polynomial-time function that may use the input. -/
theorem PolyTime.listFlatMap {l : α → List γ} {f : α × γ → List β} (hl : PolyTime l)
    (hf : PolyTime f) : PolyTime fun a => (l a).flatMap fun g => f (a, g) :=
  (hl.listMap hf).listFlatten.congr fun a => by rw [List.flatMap_def]

end list

end Machine

end MIPStar
