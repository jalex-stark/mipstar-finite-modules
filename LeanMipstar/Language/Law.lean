import LeanMipstar.Language.Protocol

/-!
# The law of a uniform binary protocol

For `\label{def:mipstar}` we check the exact sample law and acceptance predicate of every
protocol, including the zero-bit case. Distinct seeds producing the same pair add weight.
-/

namespace MIPStar.Language

open Tables

/-- One name for each possible `s`-bit seed or question of `\label{def:mipstar}`. -/
def alphabet (s : ℕ) : Alphabet (Fin (words s).length) (words s) where
  code := (words s).get
  inj := fun _ _ h => (nodup_words s).get_inj_iff.mp h
  nodup := nodup_words s
  mem := fun _ => List.mem_iff_get

private theorem index_eq (s : ℕ) (x : Fin (words s).length) : (alphabet s).index x = x := by
  apply Fin.ext
  rw [Alphabet.index_val]
  exact (nodup_words s).idxOf_getElem x.val x.isLt

private theorem fiber_count {X : Type} [Fintype X] [DecidableEq X] (l r : X → X) :
    (∑ x, ∑ y, ((Finset.univ.filter fun z => l z = x ∧ r z = y).card : ℝ)) =
      Fintype.card X := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := fun z => (l z, r z)) (by intro x _; simp)
  rw [Fintype.sum_prod_type] at h
  simp only [Prod.mk.injEq, Finset.card_univ] at h
  exact_mod_cast h.symm

namespace Protocol

variable (V : Protocol) (z : Word)

/-- Numerical question labels in `\label{def:mipstar}` for an actual seed. -/
def side (left : Bool) (i : Fin (words (V.coins z).length).length) :
    Fin (words (V.coins z).length).length :=
  let s := (V.coins z).length
  let q := V.sample (z, (words s).get i)
  ⟨(words s).idxOf (if left then q.1 else q.2), List.idxOf_lt_length_of_mem (by
    have h := V.lengths z _ ((mem_words s _).mp (List.get_mem _ i))
    exact (mem_words _ _).mpr (by cases left <;> first | exact h.1 | exact h.2))⟩

theorem weight (x y : Fin (words (V.coins z).length).length) :
    (V.game z).toGame.w x y =
      (Finset.univ.filter fun i => V.side z true i = x ∧ V.side z false i = y).card := by
  have h := Tables.weight (alphabet (V.coins z).length) (V.clock z).length
    (fun w => (V.sample (z, w)).1) (fun w => (V.sample (z, w)).2) (V.accepts z)
    (V.side z true) (V.side z false) (fun i => (List.idxOf_get _).symm)
    (fun i => (List.idxOf_get _).symm) x y
  rw [index_eq, index_eq] at h
  exact congrArg Nat.cast h

theorem total : (V.game z).toGame.total = 2 ^ (V.coins z).length := by
  change (∑ x : Fin (words (V.coins z).length).length,
    ∑ y : Fin (words (V.coins z).length).length, (V.game z).toGame.w x y) = _
  simp only [V.weight, fiber_count, Fintype.card_fin, length_words, Nat.cast_pow, Nat.cast_ofNat]

/-- Exact sampler law of `\label{def:mipstar}` for both projections of one random tape. -/
theorem distribution (x y : Fin (words (V.coins z).length).length) :
    (V.game z).toGame.μ x y =
      ((Finset.univ.filter fun i => V.side z true i = x ∧ V.side z false i = y).card : ℝ) /
        2 ^ (V.coins z).length := by
  rw [Game.μ, V.total, V.weight]

/-- Every table represents a valid finite game, even with no random bits or a zero clock. -/
theorem valid : 0 < (V.game z).toGame.total ∧ 0 < (V.game z).nA ∧ 0 < (V.game z).nB := by
  have h : 0 < (answers (V.clock z).length).length :=
    List.length_pos_of_mem ((mem_answers _ []).mpr (Nat.zero_le _))
  exact ⟨by rw [V.total]; positivity, h, h⟩

/-- Precisely the messages accepted by the flat program win in `\label{def:mipstar}`. -/
theorem predicate (x y : Fin (words (V.coins z).length).length)
    (a b : Ans (V.clock z).length) :
    (V.game z).toGame.V x y ((replies _).index a) ((replies _).index b) = true ↔
      Machine.Accepts V.check (raw z ((alphabet _).code x) ((alphabet _).code y)
        a.toList b.toList) := by
  have h := Tables.predicate (alphabet (V.coins z).length) (V.clock z).length
    (fun w => (V.sample (z, w)).1) (fun w => (V.sample (z, w)).2) (V.accepts z) x y a b
  rw [index_eq, index_eq] at h
  exact (iff_of_eq (congrArg (· = true) h)).trans (V.accepts_iff _ _ _ _ _)

end Protocol

end MIPStar.Language
