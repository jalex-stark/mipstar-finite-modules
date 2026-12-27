import LeanMipstar.Diagonal.Recognizer
import LeanMipstar.Consequences
import LeanMipstar.Semidecide.Main

/-!
# Polynomial-time, two-prover, one-round languages

Our binary convention for `\label{def:mipstar}` uses a uniform seed of `s` bits and
two questions of `s` bits. The same seed is supplied to both projections. The answer
alphabet contains all words up to a polynomial clock. The decision program has a uniform
time guarantee on *arbitrary* words, measured only in the original input length.
-/

namespace MIPStar.Language

open Machine Diagonal Tables

abbrev Word := List Bool

/-- Raw input to the decider of `\label{def:mipstar}`. The language input is in register
zero, so it may have trailing zeros. -/
def raw (z x y a b : Word) : List Word := [z, x, y, a, b]

/-- A binary two-prover, one-round protocol in `\label{def:mipstar}`. The sampler is a
polynomial-time function of input and random tape. Both the random tape length and the time
limit are produced in unary by polynomial-time programs. -/
structure Protocol where
  coins : Word → List Unit
  sample : Word × Word → Word × Word
  clock : Word → List Unit
  check : Flat
  coins_time : PolyTime coins
  sample_time : PolyTime sample
  clock_time : PolyTime clock
  lengths : ∀ z r, r.length = (coins z).length →
    (sample (z, r)).1.length = (coins z).length ∧ (sample (z, r)).2.length = (coins z).length
  halts : ∀ z x y a b, HaltsWithin check (init (raw z x y a b)) (clock z).length

namespace Protocol

variable (V : Protocol)

/-- The predicate of `\label{def:mipstar}`. Its clock is independent of the four messages. -/
def accepts (z x y a b : Word) := decide (AcceptsWithin V.check (raw z x y a b) (V.clock z).length)

/-- The game described by a protocol in `\label{def:mipstar}`. There is exactly one
unit-weight row for each seed. -/
def game (z : Word) : CGame :=
  table (V.coins z).length (V.clock z).length (fun r => (V.sample (z, r)).1)
    (fun r => (V.sample (z, r)).2) (V.accepts z)

theorem accepts_iff (z x y a b : Word) :
    V.accepts z x y a b = true ↔ Accepts V.check (raw z x y a b) :=
  decide_eq_true_iff.trans
    (accepts_iff_acceptsWithin (time_le_iff.mpr (V.halts z x y a b))).symm

open Computable in
/-- Uniformly write the finite game table of `\label{def:mipstar}`. The enumeration may be
exponential, which is allowed for the upper inclusion in `\label{cor:mip-re}`. -/
theorem computable_game : Computable V.game := by
  have hs := list_length.comp (computable_of_polyTime V.coins_time)
  have ht := list_length.comp (computable_of_polyTime V.clock_time)
  have hp := computable_of_polyTime V.sample_time
  have hi : Computable fun p : Word × Play =>
      raw p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
    list_cons.comp fst (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd))
      (list_cons.comp (fst.comp (snd.comp (snd.comp snd)))
        (list_cons.comp (snd.comp (snd.comp (snd.comp snd))) (const [])))))
  have hd : Computable₂ fun z => onPlay (V.accepts z) :=
    (acceptsWithin_computable.comp ((const V.check).pair (hi.pair (ht.comp fst)))).to₂
  exact computable_table (D := V.accepts) hs ht (fst.comp hp).to₂ (snd.comp hp).to₂ hd

end Protocol

/-- The binary one-round class in `\label{def:mipstar}`, with completeness 1 and
soundness 1/2. Only the supremum is required in the yes case. -/
def OneRound (L : Word → Prop) : Prop :=
  ∃ V : Protocol, ∀ z, (L z → (V.game z).qValue = 1) ∧
    (¬L z → (V.game z).qValue ≤ 1 / 2)

/-- The easy direction of `\label{cor:mip-re}` for the binary two-prover class,
unconditional. It uses strict lower semicomputability at the soundness threshold. -/
theorem re_of_oneRound {L : Word → Prop} (h : OneRound L) : REPred L := by
  obtain ⟨V, hV⟩ := h
  refine (REPred.comp' (re_half_lt_qValue qValueLowerSemicomputable)
    V.computable_game).of_eq fun z => ⟨fun hq => ?_, fun hz => ?_⟩
  · by_contra hz
    exact not_lt.mpr ((hV z).2 hz) hq
  · rw [(hV z).1 hz]; norm_num

end MIPStar.Language
