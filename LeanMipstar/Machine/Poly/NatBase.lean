import LeanMipstar.Machine.Poly.Flat

/-!
# Binary natural numbers: groundwork

Natural numbers are encoded by their bit lists `Nat.bits n` (least significant bit first). This
file relates the encoding to arbitrary bit lists read by `bitsVal` (which may carry trailing
zeros) and provides:

* `bitsVal` arithmetic: `natPoly_bitsVal_cons`, `natPoly_bitsVal_append`,
  `natPoly_bitsVal_lt`, `natPoly_bitsVal_replicate_false`;
* size bounds for binary numbers: `natPoly_dsize_le_of_lt` (`n < 2 ^ k → dsize n ≤ 4 k + 1`),
  `natPoly_lt_two_pow_dsize` (`n < 2 ^ dsize n`);
* `PolyTime.natBits` and `PolyTime.natOfBits` (normalisation by stripping trailing zeros);
* `PolyTime.natPolyBool3`: every function of three Booleans is polynomial-time.
-/

namespace MIPStar

namespace Machine

open Function

/-! ### `bitsVal` -/

@[simp] theorem natPoly_bitsVal_nil : bitsVal [] = 0 := rfl

theorem natPoly_bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = 2 * bitsVal l + b.toNat := Nat.bit_val b _

theorem natPoly_bitsVal_append (l m : List Bool) :
    bitsVal (l ++ m) = bitsVal l + 2 ^ l.length * bitsVal m := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.cons_append, natPoly_bitsVal_cons, natPoly_bitsVal_cons, ih, List.length_cons,
      pow_succ]
    ring

@[simp] theorem natPoly_bitsVal_replicate_false (k : ℕ) :
    bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, natPoly_bitsVal_cons, ih]; rfl

theorem natPoly_bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [natPoly_bitsVal_cons, List.length_cons, pow_succ]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    omega

/-! ### Sizes of binary numbers -/

theorem natPoly_dsize_bool_list_le (l : List Bool) : dsize l ≤ 4 * l.length + 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := polyList_dsize_bool_le b
    simp only [dsize_listCons, List.length_cons]; omega

theorem natPoly_dsize_le_size (n : ℕ) : dsize n ≤ 4 * Nat.size n + 1 := by
  rw [dsize_nat, ← Nat.size_eq_bits_len]; exact natPoly_dsize_bool_list_le _

/-- A number below `2 ^ k` has encoding size at most `4 k + 1`. -/
theorem natPoly_dsize_le_of_lt {n k : ℕ} (h : n < 2 ^ k) : dsize n ≤ 4 * k + 1 :=
  (natPoly_dsize_le_size n).trans (by have := Nat.size_le.2 h; omega)

theorem natPoly_size_lt_dsize (n : ℕ) : Nat.size n < dsize n := by
  rw [dsize_nat, ← Nat.size_eq_bits_len]; exact length_lt_dsize _

/-- A number is below `2` to the power of its encoding size. -/
theorem natPoly_lt_two_pow_dsize (n : ℕ) : n < 2 ^ dsize n :=
  (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by omega) (natPoly_size_lt_dsize n).le)

/-! ### Normalisation -/

/-- One step of stripping the most significant zeros (processed from the most significant
end). -/
def natPolyNormStep (acc : List Bool) (b : Bool) : List Bool :=
  bif acc.isEmpty && !b then [] else b :: acc

theorem natPoly_bits_bit (v : ℕ) (b : Bool) :
    natPolyNormStep (Nat.bits v) b = Nat.bits (Nat.bit b v) := by
  unfold natPolyNormStep
  by_cases h : v = 0 ∧ b = false
  · obtain ⟨rfl, rfl⟩ := h
    simp [Nat.bit_val]
  · have hb : v = 0 → b = true := fun hv => by
      cases b
      · exact absurd ⟨hv, rfl⟩ h
      · rfl
    rw [Nat.bits_append_bit _ _ hb]
    have : ((Nat.bits v).isEmpty && !b) = false := by
      cases b
      · have hv : v ≠ 0 := fun hv => h ⟨hv, rfl⟩
        have : (Nat.bits v).length ≠ 0 := by
          rw [Nat.size_eq_bits_len]; exact (Nat.size_pos.2 (Nat.pos_of_ne_zero hv)).ne'
        cases hl : Nat.bits v with
        | nil => rw [hl] at this; simp at this
        | cons _ _ => rfl
      · simp
    rw [this]; rfl

theorem natPoly_norm_eq (l : List Bool) :
    l.reverse.foldl natPolyNormStep [] = Nat.bits (bitsVal l) := by
  rw [List.foldl_reverse]
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons, ih, natPoly_bits_bit]; rfl

section poly

variable {α β γ : Type*} [DEnc α] [DEnc β] [DEnc γ]

/-- The bit list of a binary number (the encodings coincide). -/
theorem PolyTime.natBits {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => Nat.bits (f a) :=
  hf.congr fun _ => rfl

/-- **Reading a bit list** (least significant bit first, trailing zeros allowed) as a binary
number. -/
theorem PolyTime.natOfBits {l : α → List Bool} (hl : PolyTime l) :
    PolyTime fun a => bitsVal (l a) := by
  refine (PolyTime.foldl_add (step := fun q : α × (List Bool × Bool) =>
      natPolyNormStep q.2.1 q.2.2) (B := fun _ => 4) hl.listReverse PolyTime.listNil
    (PolyTime.cond (PolyTime.and (PolyTime.listIsEmpty (PolyTime.fst.comp PolyTime.snd))
        (PolyTime.not (PolyTime.snd.comp PolyTime.snd))) PolyTime.listNil
      (PolyTime.listCons (PolyTime.snd.comp PolyTime.snd) (PolyTime.fst.comp PolyTime.snd)))
    (PolyBound.const 4) fun a s g _ => ?_).congr fun a => ?_
  · have := polyList_dsize_bool_le g
    have := dsize_pos s
    dsimp only [natPolyNormStep]
    cases (s.isEmpty && !g) <;>
      simp only [cond_true, cond_false, dsize_listCons, dsize_listNil] <;> omega
  · change toDat ((l a).reverse.foldl natPolyNormStep []) = _
    rw [natPoly_norm_eq]

/-- Every function of three Booleans is polynomial-time. -/
theorem PolyTime.natPolyBool3 (g : Bool → Bool → Bool → β) :
    PolyTime fun t : Bool × (Bool × Bool) => g t.1 t.2.1 t.2.2 := by
  have h3 : ∀ x : Bool, PolyTime fun t : Bool × (Bool × Bool) =>
      bif t.2.2 then g x t.2.1 true else g x t.2.1 false := fun x =>
    PolyTime.cond (PolyTime.snd.comp PolyTime.snd)
      (PolyTime.cond (PolyTime.fst.comp PolyTime.snd) (PolyTime.const _) (PolyTime.const _)
        |>.congr fun t => by cases t.2.1 <;> rfl)
      (PolyTime.cond (PolyTime.fst.comp PolyTime.snd) (PolyTime.const _) (PolyTime.const _)
        |>.congr fun t => by cases t.2.1 <;> rfl)
  refine (PolyTime.cond PolyTime.fst (h3 true) (h3 false)).congr fun t => ?_
  rcases t with ⟨_ | _, _, _ | _⟩ <;> rfl

end poly

end Machine

end MIPStar
