import LeanMipstar.Machine.Defs

/-!
# Descriptions of flat programs

A concrete binary description of programs (the paper's `M̄`, Section 3.1), and the
`Primcodable` structure on instructions used by mathlib's computability library.

The code:

* natural numbers: `encNat n = 1^k 0 (Nat.bits n)` with `k = (Nat.bits n).length = Nat.size n`,
  a self-delimiting code of length `2 * Nat.size n + 1` (`length_encNat`);
* instructions (`encodeInstr`): a two-bit tag (`00` push, `01` pop, `10` branch, `11` halt)
  followed by the `encNat` codes of the register and jump targets, and for `push` the bit;
* programs: `encodeFlat P` is the concatenation of the instruction codes; `len P` is its length.

API (namespace `MIPStar.Machine`):

* `decNat`, `decNat_encNat`; `decInstr`, `decInstr_encodeInstr`;
  `decodeFlat : List Bool → Flat` (total), `decodeFlat_encodeFlat`, `encodeFlat_injective`.
* `instrMax`, `maxNat` (the largest register index or jump target), `instrMax_le_maxNat`.
* Bounds: `two_mul_length_le_len : 2 * P.length ≤ len P`, `length_le_len : P.length ≤ len P`,
  `len_le : len P ≤ 8 * P.length * (Nat.size (maxNat P) + 1)`.
* `instrEquiv` and the instance `Primcodable Instr` (hence `Primcodable Flat`, `Encodable Flat`).
-/

namespace MIPStar

namespace Machine

/-! ### Natural numbers -/

/-- Read a little-endian bit string as a natural number (inverse of `Nat.bits`). -/
def bitsVal (l : List Bool) : ℕ := l.foldr (fun b n => Nat.bit b n) 0

theorem bitsVal_bits (n : ℕ) : bitsVal (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bitsVal]
    · have hne : n.bits ≠ [] := by
        intro h
        have := Nat.size_eq_bits_len n
        rw [h, List.length_nil] at this
        exact absurd (Nat.size_pos.2 hn) (by omega)
      have hb : n.bits = n.bodd :: n.div2.bits := by
        rw [Nat.bodd_eq_bits_head, Nat.div2_bits_eq_tail]
        exact (List.cons_head!_tail hne).symm
      rw [hb]
      change Nat.bit _ (bitsVal _) = _
      rw [ih _ (Nat.binaryRec_decreasing (by omega)), Nat.bit_bodd_div2]

/-- The self-delimiting code of a natural number: `1^k 0` followed by the `k` bits of `n`. -/
def encNat (n : ℕ) : List Bool :=
  List.replicate (Nat.bits n).length true ++ false :: Nat.bits n

theorem length_encNat (n : ℕ) : (encNat n).length = 2 * Nat.size n + 1 := by
  simp [encNat, Nat.size_eq_bits_len]; omega

/-- Count and strip a unary prefix `1^k 0`. -/
def unaryDec : List Bool → ℕ × List Bool
  | true :: l => ((unaryDec l).1 + 1, (unaryDec l).2)
  | false :: l => (0, l)
  | [] => (0, [])

theorem unaryDec_replicate (k : ℕ) (l : List Bool) :
    unaryDec (List.replicate k true ++ false :: l) = (k, l) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, unaryDec, ih]

/-- Decode a natural number from the front of a bit string; returns the rest. -/
def decNat (l : List Bool) : ℕ × List Bool :=
  (bitsVal ((unaryDec l).2.take (unaryDec l).1), (unaryDec l).2.drop (unaryDec l).1)

theorem decNat_encNat (n : ℕ) (l : List Bool) : decNat (encNat n ++ l) = (n, l) := by
  simp only [decNat, encNat, List.append_assoc, List.cons_append, unaryDec_replicate,
    List.take_left', List.drop_left', bitsVal_bits]

/-! ### Instructions -/

/-- The code of an instruction. -/
def encodeInstr : Instr → List Bool
  | .push r b => [false, false] ++ encNat r ++ [b]
  | .pop r => [false, true] ++ encNat r
  | .branch r a b c => [true, false] ++ encNat r ++ encNat a ++ encNat b ++ encNat c
  | .halt => [true, true]

/-- Decode one instruction from the front of a bit string; returns the rest. -/
def decInstr : List Bool → Option (Instr × List Bool)
  | false :: false :: l =>
    match (decNat l).2 with
    | b :: l' => some (.push (decNat l).1 b, l')
    | [] => none
  | false :: true :: l => some (.pop (decNat l).1, (decNat l).2)
  | true :: false :: l =>
    let p1 := decNat l
    let p2 := decNat p1.2
    let p3 := decNat p2.2
    let p4 := decNat p3.2
    some (.branch p1.1 p2.1 p3.1 p4.1, p4.2)
  | true :: true :: l => some (.halt, l)
  | _ => none

theorem decInstr_encodeInstr (i : Instr) (l : List Bool) :
    decInstr (encodeInstr i ++ l) = some (i, l) := by
  cases i with
  | push r b =>
    simp only [encodeInstr, List.append_assoc, List.cons_append, List.nil_append, decInstr,
      decNat_encNat]
  | pop r => simp only [encodeInstr, List.cons_append, List.nil_append,
      decInstr, decNat_encNat]
  | branch r a b c => simp only [encodeInstr, List.append_assoc, List.cons_append,
      List.nil_append, decInstr, decNat_encNat]
  | halt => rfl

theorem two_le_length_encodeInstr (i : Instr) : 2 ≤ (encodeInstr i).length := by
  cases i <;> simp [encodeInstr]

/-! ### Programs -/

/-- The description `M̄` of a flat program: the concatenation of its instruction codes. -/
def encodeFlat (P : Flat) : List Bool := P.flatMap encodeInstr

/-- The description length `|M̄|`. -/
def len (P : Flat) : ℕ := (encodeFlat P).length

/-- Decode at most `n` instructions. -/
def decodeAux : ℕ → List Bool → Flat
  | 0, _ => []
  | n + 1, l =>
    match decInstr l with
    | none => []
    | some (i, l') => i :: decodeAux n l'

/-- The total decoder of program descriptions. -/
def decodeFlat (l : List Bool) : Flat := decodeAux l.length l

theorem encodeFlat_cons (i : Instr) (P : Flat) :
    encodeFlat (i :: P) = encodeInstr i ++ encodeFlat P := by
  simp [encodeFlat]

theorem two_mul_length_le_len (P : Flat) : 2 * P.length ≤ len P := by
  induction P with
  | nil => simp [len, encodeFlat]
  | cons i P ih =>
    simp only [len, encodeFlat_cons, List.length_append, List.length_cons] at *
    have := two_le_length_encodeInstr i; omega

theorem length_le_len (P : Flat) : P.length ≤ len P := by
  have := two_mul_length_le_len P; omega

theorem decodeAux_encodeFlat (P : Flat) (n : ℕ) (hn : P.length ≤ n) :
    decodeAux n (encodeFlat P) = P := by
  induction P generalizing n with
  | nil => cases n <;> rfl
  | cons i P ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [decodeAux, encodeFlat_cons, decInstr_encodeInstr]
    rw [ih n (by simp at hn; omega)]

/-- Decoding inverts encoding. -/
theorem decodeFlat_encodeFlat (P : Flat) : decodeFlat (encodeFlat P) = P :=
  decodeAux_encodeFlat P _ (length_le_len P)

theorem encodeFlat_injective : Function.Injective encodeFlat :=
  Function.LeftInverse.injective decodeFlat_encodeFlat

/-! ### Length bounds -/

/-- The largest natural number (register index or jump target) in an instruction. -/
def instrMax : Instr → ℕ
  | .push r _ => r
  | .pop r => r
  | .branch r a b c => max r (max a (max b c))
  | .halt => 0

/-- The largest register index or jump target in a program. -/
def maxNat (P : Flat) : ℕ := (P.map instrMax).foldr max 0

theorem instrMax_le_maxNat {P : Flat} {i : Instr} (h : i ∈ P) : instrMax i ≤ maxNat P := by
  induction P with
  | nil => simp at h
  | cons j P ih =>
    simp only [maxNat, List.map_cons, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem length_encodeInstr_le (i : Instr) {m : ℕ} (hm : instrMax i ≤ m) :
    (encodeInstr i).length ≤ 8 * (Nat.size m + 1) := by
  have hs : ∀ k, k ≤ m → Nat.size k ≤ Nat.size m := fun k hk => Nat.size_le_size hk
  cases i with
  | push r b =>
    have := hs r hm; simp [encodeInstr, length_encNat]; omega
  | pop r =>
    have := hs r hm; simp [encodeInstr, length_encNat]; omega
  | branch r a b c =>
    simp only [instrMax, max_le_iff] at hm
    have := hs r hm.1; have := hs a hm.2.1; have := hs b hm.2.2.1; have := hs c hm.2.2.2
    simp [encodeInstr, length_encNat]; omega
  | halt => simp [encodeInstr]; omega

/-- The description length is at most linear in the number of instructions times the
logarithm of the largest number occurring in the program. -/
theorem len_le (P : Flat) : len P ≤ 8 * P.length * (Nat.size (maxNat P) + 1) := by
  have key : ∀ Q : Flat, (∀ i ∈ Q, instrMax i ≤ maxNat P) →
      len Q ≤ 8 * Q.length * (Nat.size (maxNat P) + 1) := by
    intro Q hQ
    induction Q with
    | nil => simp [len, encodeFlat]
    | cons i Q ih =>
      have h1 := length_encodeInstr_le i (hQ i (by simp))
      have h2 := ih fun j hj => hQ j (by simp [hj])
      simp only [len, encodeFlat_cons, List.length_append, List.length_cons] at *
      nlinarith
  exact key P fun i hi => instrMax_le_maxNat hi

/-! ### `Primcodable` -/

/-- Instructions as a sum type. -/
def instrEquiv : Instr ≃ (ℕ × Bool) ⊕ ℕ ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕ Unit where
  toFun
    | .push r b => .inl (r, b)
    | .pop r => .inr (.inl r)
    | .branch r a b c => .inr (.inr (.inl (r, a, b, c)))
    | .halt => .inr (.inr (.inr ()))
  invFun
    | .inl (r, b) => .push r b
    | .inr (.inl r) => .pop r
    | .inr (.inr (.inl (r, a, b, c))) => .branch r a b c
    | .inr (.inr (.inr ())) => .halt
  left_inv i := by cases i <;> rfl
  right_inv s := by rcases s with ⟨_, _⟩ | _ | ⟨_, _, _, _⟩ | ⟨⟩ <;> rfl

instance : Primcodable Instr := Primcodable.ofEquiv _ instrEquiv

end Machine

end MIPStar
