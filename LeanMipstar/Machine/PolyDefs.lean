import LeanMipstar.Machine.Hoare
import LeanMipstar.Machine.Encode

/-!
# Polynomial-time functions on encoded data: definitions

The machine layer has to show that many concrete functions (deciders, samplers, the verifier
transformations of the paper) are computed by flat programs within polynomial time bounds.
Writing each of them as a register program by hand is not feasible. Instead, in the style of
mathlib's `Primrec`, this file defines a predicate `PolyTime f` on ordinary Lean functions
between encodable types, and later files prove closure properties (composition, pairing, case
analysis, bounded iteration, ...), so that polynomial-time computability of a function is proved
by following the structure of its Lean definition.

* `Dat` is the type of binary trees, the universal data type. A tree is stored in a register in
  preorder (`Dat.ser`), which is a prefix-free code, so that trees can be parsed off a stack.
* `DEnc α` is an injective encoding of `α` into `Dat`; `dsize x` is the size of the encoding of
  `x`. Natural numbers are encoded in binary (as the list of their bits, least significant
  first); a natural number in unary is a `List Unit`.
* `PolyTime f` says that a single structured program maps the serialization of `x` in register
  `0` to the serialization of `f x` in register `0`, restoring all other registers, within
  `c * (dsize x + 1) ^ c` steps.

This file contains only definitions and the injectivity proofs of the encodings; it is part of
the trusted base of the machine layer.
-/

namespace MIPStar

namespace Machine

/-- Binary trees, the universal data type of the polynomial-time layer. -/
inductive Dat
  /-- The empty tree. -/
  | nil
  /-- A node with two subtrees. -/
  | cons (a b : Dat)
  deriving DecidableEq, Repr, Inhabited

namespace Dat

/-- Preorder serialization: `nil ↦ 0` and `cons a b ↦ 1 · ser a · ser b`. A prefix-free code. -/
def ser : Dat → List Bool
  | nil => [false]
  | cons a b => true :: (ser a ++ ser b)

/-- The number of nodes of a tree (the length of its serialization). -/
def size : Dat → ℕ
  | nil => 1
  | cons a b => size a + size b + 1

end Dat

/-- An injective encoding of a type into binary trees. -/
class DEnc (α : Type*) where
  /-- The encoding. -/
  toDat : α → Dat
  /-- The encoding is injective. -/
  toDat_injective : Function.Injective toDat

export DEnc (toDat)

/-- The size of (the encoding of) `x`. -/
def dsize {α : Type*} [DEnc α] (x : α) : ℕ := (toDat x).size

instance : DEnc Dat := ⟨id, Function.injective_id⟩

instance : DEnc Unit := ⟨fun _ => .nil, fun _ _ _ => rfl⟩

/-- `false ↦ nil`, `true ↦ cons nil nil`. -/
def boolToDat : Bool → Dat
  | false => .nil
  | true => .cons .nil .nil

instance : DEnc Bool :=
  ⟨boolToDat, by intro a b h; cases a <;> cases b <;> simp_all [boolToDat]⟩

/-- A pair is a node. -/
instance {α β : Type*} [DEnc α] [DEnc β] : DEnc (α × β) :=
  ⟨fun p => .cons (toDat p.1) (toDat p.2), by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Dat.cons.injEq] at h
    exact Prod.ext (DEnc.toDat_injective h.1) (DEnc.toDat_injective h.2)⟩

/-- A list is a right comb: `[] ↦ nil`, `a :: l ↦ cons a l`. -/
def listToDat {α : Type*} [DEnc α] : List α → Dat
  | [] => .nil
  | a :: l => .cons (toDat a) (listToDat l)

theorem listToDat_injective {α : Type*} [DEnc α] :
    Function.Injective (listToDat (α := α)) := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons b l' => simp [listToDat] at h
  | cons a l ih =>
    intro l' h
    cases l' with
    | nil => simp [listToDat] at h
    | cons b l' =>
      simp only [listToDat, Dat.cons.injEq] at h
      rw [DEnc.toDat_injective h.1, ih h.2]

instance {α : Type*} [DEnc α] : DEnc (List α) := ⟨listToDat, listToDat_injective⟩

/-- `none ↦ nil`, `some a ↦ cons a nil`. -/
def optionToDat {α : Type*} [DEnc α] : Option α → Dat
  | none => .nil
  | some a => .cons (toDat a) .nil

instance {α : Type*} [DEnc α] : DEnc (Option α) :=
  ⟨optionToDat, by
    intro a b h
    cases a <;> cases b <;> simp only [optionToDat, Dat.cons.injEq, and_true, reduceCtorEq] at h
    · rfl
    · rw [DEnc.toDat_injective h]⟩

/-- `inl a ↦ cons nil a`, `inr b ↦ cons (cons nil nil) b`. -/
def sumToDat {α β : Type*} [DEnc α] [DEnc β] : α ⊕ β → Dat
  | .inl a => .cons .nil (toDat a)
  | .inr b => .cons (.cons .nil .nil) (toDat b)

instance {α β : Type*} [DEnc α] [DEnc β] : DEnc (α ⊕ β) :=
  ⟨sumToDat, by
    intro a b h
    cases a <;> cases b <;>
      simp only [sumToDat, Dat.cons.injEq, true_and, reduceCtorEq, false_and] at h
    · rw [DEnc.toDat_injective h]
    · rw [DEnc.toDat_injective h]⟩

/-- Natural numbers are encoded in binary: the list of bits, least significant first. (A natural
number in unary is a `List Unit`.) -/
instance : DEnc ℕ :=
  ⟨fun n => listToDat (Nat.bits n), fun _ _ h =>
    Function.LeftInverse.injective bitsVal_bits (listToDat_injective h)⟩

/-- **Polynomial-time computability.** There are a structured program `p` and a constant `c`
such that, for every input `x`: started from any store with the serialization of `x` in register
`0` and with the other registers used by `p` empty, `p` halts within `c * (dsize x + 1) ^ c`
steps in the store that differs from the initial one only in register `0`, which holds the
serialization of `f x`. -/
def PolyTime {α β : Type*} [DEnc α] [DEnc β] (f : α → β) : Prop :=
  ∃ (p : Prog) (c : ℕ), ∀ (x : α) (σ : Store), σ 0 = (toDat x).ser →
    (∀ r ∈ p.regs, r ≠ 0 → σ r = []) →
    Prog.Runs p σ (Function.update σ 0 (toDat (f x)).ser) (c * (dsize x + 1) ^ c)

/-- Polynomial-time computability of a function of two arguments (uncurried). -/
def PolyTime₂ {α β γ : Type*} [DEnc α] [DEnc β] [DEnc γ] (f : α → β → γ) : Prop :=
  PolyTime fun p : α × β => f p.1 p.2

end Machine

end MIPStar
