import LeanMipstar.Machine.Poly.NatAdd

/-!
# Binary multiplication, division, powers

* `PolyTime.natMul` (schoolbook: a fold over the bits of the second factor with a shifted copy
  of the first and an accumulator);
* `PolyTime.natDiv`, `PolyTime.natMod` (long division from the most significant bit),
  `PolyTime.natDiv2`, `PolyTime.natMod2`;
* `PolyTime.natPowUnary` (unary exponent), `PolyTime.natTwoPowUnary`,
  `PolyTime.natShiftLeft`, `PolyTime.natMulPow2`;
* `PolyTime.natOfLength` (length of a list, in binary), `PolyTime.natSize`;
* `DEnc (Fin n)` (the value in binary), `PolyTime.finVal`, `PolyTime.finOfNatMod`.
-/

namespace MIPStar

namespace Machine

open Function

/-- Two numbers below `2 ^ k` form a pair of size at most `8 k + 3`. -/
theorem natPoly_dsize_pair_le {p q k : ℕ} (hp : p < 2 ^ k) (hq : q < 2 ^ k) :
    dsize (p, q) ≤ 8 * k + 3 := by
  have := natPoly_dsize_le_of_lt hp; have := natPoly_dsize_le_of_lt hq
  rw [dsize_pair]; omega

/-! ### Multiplication -/

/-- Schoolbook multiplication step: double the shifted factor, add it if the bit is set. -/
def natPolyMulStep (s : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (s.1 + s.1, bif b then s.2 + s.1 else s.2)

theorem natPoly_foldl_mul : ∀ (L : List Bool) (s acc : ℕ),
    L.foldl natPolyMulStep (s, acc) = (s * 2 ^ L.length, acc + s * bitsVal L)
  | [], s, acc => by simp
  | b :: L, s, acc => by
    rw [List.foldl_cons]
    change L.foldl natPolyMulStep (s + s, bif b then acc + s else acc) = _
    rw [natPoly_foldl_mul L, natPoly_bitsVal_cons, List.length_cons, pow_succ]
    cases b <;> simp only [cond_true, cond_false, Bool.toNat_true, Bool.toNat_false,
      Prod.mk.injEq] <;> constructor <;> ring

/-! ### Division -/

/-- Long division step on (quotient, remainder) with the next bit of the dividend. -/
def natPolyDivStep (g : ℕ) (s : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  if g ≤ 2 * s.2 + b.toNat then (2 * s.1 + 1, 2 * s.2 + b.toNat - g)
  else (2 * s.1, 2 * s.2 + b.toNat)

/-- The value of a most-significant-first bit list. -/
def natPolyMsbVal (L : List Bool) : ℕ := L.foldl (fun v b => 2 * v + b.toNat) 0

theorem natPoly_msbVal_append (L : List Bool) (b : Bool) :
    natPolyMsbVal (L ++ [b]) = 2 * natPolyMsbVal L + b.toNat := by
  simp [natPolyMsbVal, List.foldl_append]

theorem natPoly_msbVal_reverse (L : List Bool) : natPolyMsbVal L.reverse = bitsVal L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.reverse_cons, natPoly_msbVal_append, ih, natPoly_bitsVal_cons]

theorem natPoly_divStep_spec (g : ℕ) (s : ℕ × ℕ) (b : Bool) (V : ℕ) (h2 : s.2 = V % g)
    (h1 : 0 < g → s.1 = V / g) :
    (natPolyDivStep g s b).2 = (2 * V + b.toNat) % g ∧
      (0 < g → (natPolyDivStep g s b).1 = (2 * V + b.toNat) / g) := by
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [natPolyDivStep, h2]
  have hmod := Nat.mod_lt V hg
  have hdm := Nat.div_add_mod V g
  unfold natPolyDivStep
  rw [h2, h1 hg]
  split_ifs with h
  · have := (Nat.div_mod_unique (a := 2 * V + b.toNat) (c := 2 * (V % g) + b.toNat - g)
      (d := 2 * (V / g) + 1) hg).2 ⟨by
        rw [show g * (2 * (V / g) + 1) = 2 * (g * (V / g)) + g by ring]
        generalize g * (V / g) = P at *; omega, by omega⟩
    exact ⟨this.2.symm, fun _ => this.1.symm⟩
  · have := (Nat.div_mod_unique (a := 2 * V + b.toNat) (c := 2 * (V % g) + b.toNat)
      (d := 2 * (V / g)) hg).2 ⟨by
        rw [show g * (2 * (V / g)) = 2 * (g * (V / g)) by ring]
        generalize g * (V / g) = P at *; omega, by omega⟩
    exact ⟨this.2.symm, fun _ => this.1.symm⟩

theorem natPoly_foldl_div (g : ℕ) (L : List Bool) :
    (L.foldl (natPolyDivStep g) (0, 0)).2 = natPolyMsbVal L % g ∧
      (0 < g → (L.foldl (natPolyDivStep g) (0, 0)).1 = natPolyMsbVal L / g) := by
  induction L using List.reverseRecOn with
  | nil => simp [natPolyMsbVal]
  | append_singleton L b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, natPoly_msbVal_append]
    exact natPoly_divStep_spec g _ b _ ih.1 ih.2

theorem natPoly_foldl_div_lt (g : ℕ) (L : List Bool) :
    (L.foldl (natPolyDivStep g) (0, 0)).1 < 2 ^ L.length ∧
      (L.foldl (natPolyDivStep g) (0, 0)).2 < 2 ^ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ]
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    generalize L.foldl (natPolyDivStep g) (0, 0) = st at ih ⊢
    obtain ⟨q, r⟩ := st
    unfold natPolyDivStep
    dsimp only at ih ⊢
    split_ifs <;> dsimp only <;> omega

section poly

variable {α β γ : Type*} [DEnc α] [DEnc β] [DEnc γ]
variable {f g : α → ℕ}

/-- `Bool.toNat`. -/
theorem PolyTime.natBoolToNat {b : α → Bool} (hb : PolyTime b) :
    PolyTime fun a => (b a).toNat :=
  (PolyTime.cond hb (PolyTime.const 1) (PolyTime.const 0)).congr fun a => by cases b a <;> rfl

/-- **Multiplication** of binary numbers. -/
theorem PolyTime.natMul (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a * g a := by
  obtain ⟨c, hc⟩ := ((PolyBound.const 8).mul (hf.sizeBound.add hg.sizeBound)).add
    (PolyBound.const 3)
  have hstep : PolyTime fun q : α × ((ℕ × ℕ) × Bool) => natPolyMulStep q.2.1 q.2.2 :=
    ((PolyTime.fst.comp (PolyTime.fst.comp PolyTime.snd)).natAdd
      (PolyTime.fst.comp (PolyTime.fst.comp PolyTime.snd))).pair
      (PolyTime.cond (PolyTime.snd.comp PolyTime.snd)
        ((PolyTime.snd.comp (PolyTime.fst.comp PolyTime.snd)).natAdd
          (PolyTime.fst.comp (PolyTime.fst.comp PolyTime.snd)))
        (PolyTime.snd.comp (PolyTime.fst.comp PolyTime.snd)))
  refine (PolyTime.snd.comp (PolyTime.foldl (step := fun q => natPolyMulStep q.2.1 q.2.2)
    hg.natBits (hf.pair (PolyTime.const 0)) hstep ⟨c, fun a i hi => ?_⟩)).congr fun a => ?_
  · change dsize (((g a).bits.take i).foldl natPolyMulStep (f a, 0)) ≤ _
    rw [natPoly_foldl_mul]
    have hi' : i < dsize (g a) := by
      have := natPoly_size_lt_dsize (g a); rw [Nat.size_eq_bits_len] at hi; omega
    have hf' := natPoly_lt_two_pow_dsize (f a)
    have hL := natPoly_bitsVal_lt ((g a).bits.take i)
    have hlen : ((g a).bits.take i).length ≤ i := List.length_take_le _ _
    have hP : 2 ^ ((g a).bits.take i).length ≤ 2 ^ (dsize (g a)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have e : 2 ^ (dsize (f a) + dsize (g a)) = 2 ^ dsize (f a) * 2 ^ dsize (g a) := pow_add _ _ _
    have h1 : f a * 2 ^ ((g a).bits.take i).length < 2 ^ (dsize (f a) + dsize (g a)) := by
      rw [e]; exact Nat.mul_lt_mul_of_lt_of_le hf' hP (by positivity)
    have h2 : 0 + f a * bitsVal ((g a).bits.take i) < 2 ^ (dsize (f a) + dsize (g a)) := by
      rw [e, zero_add]
      exact Nat.mul_lt_mul_of_lt_of_le hf' (hL.le.trans hP) (by positivity)
    exact (natPoly_dsize_pair_le h1 h2).trans (hc a)
  · change toDat (((g a).bits.foldl natPolyMulStep (f a, 0)).2) = _
    rw [natPoly_foldl_mul, bitsVal_bits, zero_add]

/-- Long division as a fold over the bits of the dividend, most significant first. -/
theorem PolyTime.natPolyDivFold (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a).bits.reverse.foldl (natPolyDivStep (g a)) (0, 0) := by
  obtain ⟨c, hc⟩ := ((PolyBound.const 8).mul hf.sizeBound).add (PolyBound.const 3)
  have hr : PolyTime fun q : α × ((ℕ × ℕ) × Bool) =>
      2 * q.2.1.2 + (q.2.2).toNat :=
    ((PolyTime.const 2).natMul (PolyTime.snd.comp (PolyTime.fst.comp PolyTime.snd))).natAdd
      (PolyTime.snd.comp PolyTime.snd).natBoolToNat
  have hq : PolyTime fun q : α × ((ℕ × ℕ) × Bool) => 2 * q.2.1.1 :=
    (PolyTime.const 2).natMul (PolyTime.fst.comp (PolyTime.fst.comp PolyTime.snd))
  have hstep : PolyTime fun q : α × ((ℕ × ℕ) × Bool) => natPolyDivStep (g q.1) q.2.1 q.2.2 :=
    (PolyTime.ite ((hg.comp PolyTime.fst).natLe hr)
      ((hq.natSucc).pair (hr.natSub (hg.comp PolyTime.fst))) (hq.pair hr)).congr fun q => rfl
  refine PolyTime.foldl (step := fun q => natPolyDivStep (g q.1) q.2.1 q.2.2)
    hf.natBits.listReverse (PolyTime.const (0, 0)) hstep ⟨c, fun a i hi => ?_⟩
  have hb := natPoly_foldl_div_lt (g a) ((f a).bits.reverse.take i)
  have hlen : ((f a).bits.reverse.take i).length ≤ dsize (f a) := by
    have := natPoly_size_lt_dsize (f a)
    rw [List.length_take, List.length_reverse, Nat.size_eq_bits_len]; omega
  have hP := Nat.pow_le_pow_right (show 0 < 2 by omega) hlen
  exact (natPoly_dsize_pair_le (hb.1.trans_le hP) (hb.2.trans_le hP)).trans (hc a)

/-- **Remainder** of binary numbers (`x % 0 = x`). -/
theorem PolyTime.natMod (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a % g a :=
  (PolyTime.snd.comp (hf.natPolyDivFold hg)).congr fun a => by
    change toDat ((f a).bits.reverse.foldl (natPolyDivStep (g a)) (0, 0)).2 = _
    rw [(natPoly_foldl_div _ _).1, natPoly_msbVal_reverse, bitsVal_bits]

/-- **Quotient** of binary numbers (`x / 0 = 0`). -/
theorem PolyTime.natDiv (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun a => f a / g a := by
  refine (PolyTime.ite (hg.eq (PolyTime.const 0)) (PolyTime.const 0)
    (PolyTime.fst.comp (hf.natPolyDivFold hg))).congr fun a => ?_
  by_cases h : g a = 0
  · simp [h]
  · simp only [h, if_false]
    rw [(natPoly_foldl_div _ _).2 (Nat.pos_of_ne_zero h), natPoly_msbVal_reverse, bitsVal_bits]

/-- Halving. -/
theorem PolyTime.natDiv2 (hf : PolyTime f) : PolyTime fun a => f a / 2 :=
  hf.natDiv (PolyTime.const 2)

/-- Parity, as a number. -/
theorem PolyTime.natMod2 (hf : PolyTime f) : PolyTime fun a => f a % 2 :=
  hf.natMod (PolyTime.const 2)

/-- Parity, as a Boolean (`Nat.bodd`). -/
theorem PolyTime.natBodd (hf : PolyTime f) : PolyTime fun a => (f a).bodd :=
  (hf.natMod2.eq (PolyTime.const 1)).congr fun a => by
    rw [Nat.mod_two_of_bodd]; cases (f a).bodd <;> rfl

/-! ### Powers and shifts with a unary exponent -/

theorem natPoly_iterate_mul (x : ℕ) : ∀ i, (fun s => s * x)^[i] 1 = x ^ i
  | 0 => rfl
  | i + 1 => by rw [Function.iterate_succ_apply', natPoly_iterate_mul x i, pow_succ]

/-- **Power** with a unary exponent `(e a).length`. -/
theorem PolyTime.natPowUnary {e : α → List γ} (hf : PolyTime f) (he : PolyTime e) :
    PolyTime fun a => f a ^ (e a).length := by
  obtain ⟨c, hc⟩ := ((PolyBound.const 4).mul (hf.sizeBound.mul he.sizeBound)).add
    (PolyBound.const 5)
  refine (PolyTime.iterate (step := fun p : α × ℕ => p.2 * f p.1) he (PolyTime.const 1)
    (PolyTime.snd.natMul (hf.comp PolyTime.fst)) ⟨c, fun a i hi => ?_⟩).congr fun a => ?_
  · change dsize ((fun s => s * f a)^[i] 1) ≤ _
    rw [natPoly_iterate_mul]
    have h1 : f a ^ i ≤ 2 ^ (dsize (f a) * dsize (e a)) := by
      have := length_lt_dsize (e a)
      calc f a ^ i ≤ (2 ^ dsize (f a)) ^ i :=
            Nat.pow_le_pow_left (natPoly_lt_two_pow_dsize _).le _
        _ = 2 ^ (dsize (f a) * i) := by rw [← pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
    have h2 := natPoly_dsize_le_of_lt (lt_of_le_of_lt h1
      (Nat.pow_lt_pow_right (show 1 < 2 by omega) (Nat.lt_succ_self _)))
    have := hc a
    dsimp only at this ⊢
    omega
  · change toDat ((fun s => s * f a)^[(e a).length] 1) = _
    rw [natPoly_iterate_mul]

/-- `2 ^ (e a).length` in binary. -/
theorem PolyTime.natTwoPowUnary {e : α → List γ} (he : PolyTime e) :
    PolyTime fun a => 2 ^ (e a).length :=
  (PolyTime.const 2).natPowUnary he

/-- Multiplication by a power of two with a unary exponent. -/
theorem PolyTime.natMulPow2 {e : α → List γ} (hf : PolyTime f) (he : PolyTime e) :
    PolyTime fun a => f a * 2 ^ (e a).length :=
  hf.natMul he.natTwoPowUnary

/-- Left shift by a unary amount. -/
theorem PolyTime.natShiftLeft {e : α → List γ} (hf : PolyTime f) (he : PolyTime e) :
    PolyTime fun a => f a <<< (e a).length :=
  (hf.natMulPow2 he).congr fun a => by rw [Nat.shiftLeft_eq]

/-! ### Lengths and sizes -/

theorem natPoly_iterate_succ : ∀ i, (fun s : ℕ => s + 1)^[i] 0 = i
  | 0 => rfl
  | i + 1 => by rw [Function.iterate_succ_apply', natPoly_iterate_succ i]

/-- **Length of a list, in binary.** -/
theorem PolyTime.natOfLength {l : α → List β} (hl : PolyTime l) :
    PolyTime fun a => (l a).length := by
  obtain ⟨c, hc⟩ := ((PolyBound.const 4).mul hl.sizeBound).add (PolyBound.const 1)
  refine (PolyTime.iterate (step := fun p : α × ℕ => p.2 + 1) hl (PolyTime.const 0)
    PolyTime.snd.natSucc ⟨c, fun a i hi => ?_⟩).congr fun a => ?_
  · change dsize ((fun s : ℕ => s + 1)^[i] 0) ≤ _
    rw [natPoly_iterate_succ]
    have h1 := natPoly_dsize_le_of_lt (Nat.lt_two_pow_self (n := i))
    have := length_lt_dsize (l a)
    have := hc a
    dsimp only at this; omega
  · change toDat ((fun s : ℕ => s + 1)^[(l a).length] 0) = _
    rw [natPoly_iterate_succ]

/-- `Nat.size` (the number of bits), in binary. -/
theorem PolyTime.natSize (hf : PolyTime f) : PolyTime fun a => Nat.size (f a) :=
  hf.natBits.natOfLength.congr fun a => by rw [Nat.size_eq_bits_len]

end poly

/-! ### `Fin n` -/

/-- `Fin n` is encoded by its value, in binary. -/
instance natPolyDEncFin (n : ℕ) : DEnc (Fin n) :=
  ⟨fun i => toDat i.val, fun _ _ h => Fin.ext (DEnc.toDat_injective h)⟩

section fin

variable {α : Type*} [DEnc α] {n : ℕ}

/-- `Fin.val`. -/
theorem PolyTime.finVal {f : α → Fin n} (hf : PolyTime f) : PolyTime fun a => (f a).val :=
  hf.congr fun _ => rfl

/-- Reduction modulo `n + 1` into `Fin (n + 1)`. -/
theorem PolyTime.finOfNatMod {f : α → ℕ} (hf : PolyTime f) :
    PolyTime fun a => (⟨f a % (n + 1), Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1)) :=
  (hf.natMod (PolyTime.const (n + 1))).congr fun _ => rfl

end fin

end Machine

end MIPStar
