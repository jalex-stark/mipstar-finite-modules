import LeanMipstar.Machine.Poly.NatBase

/-!
# Binary addition, subtraction and comparison

Ripple-carry over the zipped (zero-padded) bit lists of the two arguments:

* `natPolyRun op c z`: run a carry automaton `op` over a list of bit pairs, with
  `PolyTime.natPolyRun` (a fold with a Boolean carry);
* `natPolyPad x y`: the two bit lists padded with zeros to a common length, zipped;
* `PolyTime.natAdd`, `PolyTime.natSub` (truncated), `PolyTime.natLt`, `PolyTime.natLe`,
  `PolyTime.natMin`, `PolyTime.natMax`, `PolyTime.natSucc`, `PolyTime.natPred`.
-/

namespace MIPStar

namespace Machine

open Function

/-- Run a carry automaton `op c x y = (output bit, new carry)` over a list of bit pairs; returns
the output bits and the final carry. -/
def natPolyRun (op : Bool → Bool → Bool → Bool × Bool) :
    Bool → List (Bool × Bool) → List Bool × Bool
  | c, [] => ([], c)
  | c, p :: t =>
    ((op c p.1 p.2).1 :: (natPolyRun op (op c p.1 p.2).2 t).1,
      (natPolyRun op (op c p.1 p.2).2 t).2)

/-- The fold step implementing `natPolyRun` (output bits accumulated in reverse). -/
def natPolyRunStep (op : Bool → Bool → Bool → Bool × Bool) (s : Bool × List Bool)
    (p : Bool × Bool) : Bool × List Bool :=
  ((op s.1 p.1 p.2).2, (op s.1 p.1 p.2).1 :: s.2)

theorem natPoly_foldl_run (op : Bool → Bool → Bool → Bool × Bool) :
    ∀ (z : List (Bool × Bool)) (c : Bool) (acc : List Bool),
    z.foldl (natPolyRunStep op) (c, acc) =
      ((natPolyRun op c z).2, (natPolyRun op c z).1.reverse ++ acc)
  | [], _, _ => rfl
  | p :: t, c, acc => by
    rw [List.foldl_cons]
    simp only [natPolyRunStep, natPolyRun]
    rw [natPoly_foldl_run op t]
    simp

theorem natPoly_run_length (op : Bool → Bool → Bool → Bool × Bool) :
    ∀ (c : Bool) (z : List (Bool × Bool)), (natPolyRun op c z).1.length = z.length
  | _, [] => rfl
  | c, _ :: t => by simp [natPolyRun, natPoly_run_length op _ t]

/-- The output padded zipping of two bit lists. -/
def natPolyPad (x y : List Bool) : List (Bool × Bool) :=
  (x ++ List.replicate y.length false).zip (y ++ List.replicate x.length false)

theorem natPoly_pad_fst (x y : List Bool) :
    (natPolyPad x y).map Prod.fst = x ++ List.replicate y.length false :=
  List.map_fst_zip (by simp; omega)

theorem natPoly_pad_snd (x y : List Bool) :
    (natPolyPad x y).map Prod.snd = y ++ List.replicate x.length false :=
  List.map_snd_zip (by simp; omega)

theorem natPoly_pad_length (x y : List Bool) :
    (natPolyPad x y).length = x.length + y.length := by
  simp [natPolyPad]; omega

theorem natPoly_bitsVal_pad_fst (x y : List Bool) :
    bitsVal ((natPolyPad x y).map Prod.fst) = bitsVal x := by
  rw [natPoly_pad_fst, natPoly_bitsVal_append]; simp

theorem natPoly_bitsVal_pad_snd (x y : List Bool) :
    bitsVal ((natPolyPad x y).map Prod.snd) = bitsVal y := by
  rw [natPoly_pad_snd, natPoly_bitsVal_append]; simp

/-! ### The automata -/

/-- Full adder: output bit and carry. -/
def natPolyAddOp (c x y : Bool) : Bool × Bool :=
  (xor c (xor x y), (x && y) || (c && (x || y)))

/-- Full subtractor: output bit and borrow. -/
def natPolySubOp (c x y : Bool) : Bool × Bool :=
  (xor c (xor x y), (!x && (y || c)) || (x && y && c))

theorem natPoly_addOp_val (c x y : Bool) :
    (natPolyAddOp c x y).1.toNat + 2 * (natPolyAddOp c x y).2.toNat =
      x.toNat + y.toNat + c.toNat := by
  cases c <;> cases x <;> cases y <;> rfl

theorem natPoly_subOp_val (c x y : Bool) :
    (natPolySubOp c x y).1.toNat + y.toNat + c.toNat =
      x.toNat + 2 * (natPolySubOp c x y).2.toNat := by
  cases c <;> cases x <;> cases y <;> rfl

theorem natPoly_run_add : ∀ (c : Bool) (z : List (Bool × Bool)),
    bitsVal (natPolyRun natPolyAddOp c z).1 + 2 ^ z.length * (natPolyRun natPolyAddOp c z).2.toNat =
      bitsVal (z.map Prod.fst) + bitsVal (z.map Prod.snd) + c.toNat
  | c, [] => by simp [natPolyRun]
  | c, (x, y) :: t => by
    have ih := natPoly_run_add (natPolyAddOp c x y).2 t
    have hb := natPoly_addOp_val c x y
    simp only [natPolyRun, List.map_cons, natPoly_bitsVal_cons, List.length_cons, pow_succ]
    nlinarith

theorem natPoly_run_sub : ∀ (c : Bool) (z : List (Bool × Bool)),
    bitsVal (natPolyRun natPolySubOp c z).1 + bitsVal (z.map Prod.snd) + c.toNat =
      bitsVal (z.map Prod.fst) + 2 ^ z.length * (natPolyRun natPolySubOp c z).2.toNat
  | c, [] => by simp [natPolyRun]
  | c, (x, y) :: t => by
    have ih := natPoly_run_sub (natPolySubOp c x y).2 t
    have hb := natPoly_subOp_val c x y
    simp only [natPolyRun, List.map_cons, natPoly_bitsVal_cons, List.length_cons, pow_succ]
    nlinarith

/-- Sum of two bit lists. -/
def natPolyAddBits (x y : List Bool) : List Bool :=
  (natPolyRun natPolyAddOp false (natPolyPad x y)).1 ++
    [(natPolyRun natPolyAddOp false (natPolyPad x y)).2]

theorem natPoly_addBits_val (x y : List Bool) :
    bitsVal (natPolyAddBits x y) = bitsVal x + bitsVal y := by
  have h := natPoly_run_add false (natPolyPad x y)
  rw [natPoly_bitsVal_pad_fst, natPoly_bitsVal_pad_snd] at h
  rw [natPolyAddBits, natPoly_bitsVal_append, natPoly_run_length, natPoly_bitsVal_cons,
    natPoly_bitsVal_nil]
  simpa using h

/-- Subtraction: `(r, b)` with `b = decide (x < y)` and `r = x - y` when `b = false`. -/
theorem natPoly_sub_spec (f g : ℕ) :
    ((natPolyRun natPolySubOp false (natPolyPad f.bits g.bits)).2 = decide (f < g)) ∧
    (f < g ∨ bitsVal (natPolyRun natPolySubOp false (natPolyPad f.bits g.bits)).1 = f - g) := by
  have h := natPoly_run_sub false (natPolyPad f.bits g.bits)
  rw [natPoly_bitsVal_pad_fst, natPoly_bitsVal_pad_snd, bitsVal_bits, bitsVal_bits] at h
  have hlt := natPoly_bitsVal_lt (natPolyRun natPolySubOp false (natPolyPad f.bits g.bits)).1
  rw [natPoly_run_length] at hlt
  generalize natPolyRun natPolySubOp false (natPolyPad f.bits g.bits) = r at h hlt ⊢
  generalize 2 ^ (natPolyPad f.bits g.bits).length = P at h hlt
  rcases r with ⟨R, _ | _⟩
  · simp only [Bool.toNat_false, mul_zero, add_zero] at h hlt ⊢
    refine ⟨by simp; omega, Or.inr (by omega)⟩
  · simp only [Bool.toNat_true, Bool.toNat_false, mul_one, add_zero] at h hlt ⊢
    exact ⟨by simp; omega, Or.inl (by omega)⟩

section poly

variable {α β γ : Type*} [DEnc α] [DEnc β] [DEnc γ]

/-- Running a carry automaton over a polynomial-time list of bit pairs. -/
theorem PolyTime.natPolyRunPoly (op : Bool → Bool → Bool → Bool × Bool) {c : α → Bool}
    {z : α → List (Bool × Bool)} (hc : PolyTime c) (hz : PolyTime z) :
    PolyTime fun a => natPolyRun op (c a) (z a) := by
  have hop : PolyTime fun q : α × ((Bool × List Bool) × (Bool × Bool)) =>
      op q.2.1.1 q.2.2.1 q.2.2.2 :=
    (PolyTime.natPolyBool3 op).comp ((PolyTime.fst.comp (PolyTime.fst.comp PolyTime.snd)).pair
      (PolyTime.snd.comp PolyTime.snd))
  have hf := PolyTime.foldl_add (step := fun q : α × ((Bool × List Bool) × (Bool × Bool)) =>
      natPolyRunStep op q.2.1 q.2.2) (B := fun _ => 6) hz (hc.pair PolyTime.listNil)
    ((PolyTime.snd.comp hop).pair (PolyTime.listCons (PolyTime.fst.comp hop)
      (PolyTime.snd.comp (PolyTime.fst.comp PolyTime.snd))))
    (PolyBound.const 6) fun a s g _ => by
      obtain ⟨c, l⟩ := s
      have := polyList_dsize_bool_le (op c g.1 g.2).1
      have := polyList_dsize_bool_le (op c g.1 g.2).2
      have := dsize_pos c
      simp only [natPolyRunStep, dsize_pair, dsize_listCons]; omega
  refine ((PolyTime.snd.comp hf).listReverse.pair (PolyTime.fst.comp hf)).congr fun a => ?_
  change toDat (((z a).foldl (natPolyRunStep op) (c a, [])).2.reverse,
    ((z a).foldl (natPolyRunStep op) (c a, [])).1) = _
  rw [natPoly_foldl_run]; simp

/-- Padded zipping. -/
theorem PolyTime.natPolyPadPoly {x y : α → List Bool} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun a => natPolyPad (x a) (y a) :=
  PolyTime.listZip (hx.listAppend (hy.listReplicate (PolyTime.const false)))
    (hy.listAppend (hx.listReplicate (PolyTime.const false)))

variable {f g : α → ℕ}

/-- **Addition** of binary numbers. -/
theorem PolyTime.natAdd (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a + g a := by
  have hr := PolyTime.natPolyRunPoly natPolyAddOp (PolyTime.const false)
    (PolyTime.natPolyPadPoly hf.natBits hg.natBits)
  refine (PolyTime.natOfBits ((PolyTime.fst.comp hr).listAppend
    (PolyTime.listCons (PolyTime.snd.comp hr) PolyTime.listNil))).congr fun a => ?_
  change toDat (bitsVal (natPolyAddBits (f a).bits (g a).bits)) = _
  rw [natPoly_addBits_val, bitsVal_bits, bitsVal_bits]

theorem PolyTime.natPolySubRun (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => natPolyRun natPolySubOp false (natPolyPad (f a).bits (g a).bits) :=
  PolyTime.natPolyRunPoly natPolySubOp (PolyTime.const false)
    (PolyTime.natPolyPadPoly hf.natBits hg.natBits)

/-- **Strict comparison** of binary numbers. -/
theorem PolyTime.natLt (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a < g a) :=
  (PolyTime.snd.comp (hf.natPolySubRun hg)).congr fun a => by
    rw [(natPoly_sub_spec (f a) (g a)).1]

/-- **Comparison** `≤` of binary numbers. -/
theorem PolyTime.natLe (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a ≤ g a) :=
  (hg.natLt hf).not.congr fun a => by
    by_cases h : f a ≤ g a
    · simp [h, not_lt.2 h]
    · simp [h, lt_of_not_ge h]

/-- **Truncated subtraction** of binary numbers. -/
theorem PolyTime.natSub (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a - g a := by
  refine (PolyTime.cond (hf.natLt hg) (PolyTime.const 0)
    (PolyTime.natOfBits (PolyTime.fst.comp (hf.natPolySubRun hg)))).congr fun a => ?_
  rcases (natPoly_sub_spec (f a) (g a)).2 with h | h
  · simp [h, Nat.sub_eq_zero_of_le h.le]
  · by_cases h' : f a < g a
    · simp [h', Nat.sub_eq_zero_of_le h'.le]
    · simp only [h', decide_false, cond_false]; rw [h]

/-- `min` of binary numbers. -/
theorem PolyTime.natMin (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => min (f a) (g a) :=
  (PolyTime.ite (hf.natLe hg) hf hg).congr fun a => by
    by_cases h : f a ≤ g a <;> simp [h, min_def]

/-- `max` of binary numbers. -/
theorem PolyTime.natMax (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => max (f a) (g a) :=
  (PolyTime.ite (hf.natLe hg) hg hf).congr fun a => by
    by_cases h : f a ≤ g a <;> simp [h, max_def]

/-- Successor of a binary number. -/
theorem PolyTime.natSucc (hf : PolyTime f) : PolyTime fun a => f a + 1 :=
  hf.natAdd (PolyTime.const 1)

/-- Predecessor (truncated) of a binary number. -/
theorem PolyTime.natPred (hf : PolyTime f) : PolyTime fun a => f a - 1 :=
  hf.natSub (PolyTime.const 1)

end poly

end Machine

end MIPStar
