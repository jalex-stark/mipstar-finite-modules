import Mathlib
import LeanMipstar.Game.Defs
import LeanMipstar.Game.Basic
import LeanMipstar.Statement

/-!
# Consequences of MIP* = RE

Every result here assumes the halting reduction `HaltingReducesToQValueGap` (the computability
form of the main theorem, not proved in this file). From it we derive: undecidability of
separating value-`1` games from value-`≤ 1/2` games; with lower semicomputability of the entangled
value, the characterization of r.e. sets as those many-one reducing to the gap problem (a
computability-level form of MIP* = RE, with no verifier time bounds); and, with upper
semicomputability of the commuting-operator value as well, a negative answer to Tsirelson's
problem in the form of some game whose entangled value is strictly below its commuting-operator
value.
-/

namespace MIPStar

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-! ### General computability lemmas -/

/-- Computable predicates pull back along computable maps. -/
theorem ComputablePred.comp' {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hp
  exact ComputablePred.computable_iff.2 ⟨fun a => g (f a), hg.comp hf, rfl⟩

/-- R.e. predicates pull back along computable maps. -/
theorem REPred.comp' {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred fun a => p (f a) :=
  Partrec.comp hp hf

/-- A partial recursive function defined everywhere is computable. -/
theorem Partrec.computable_get {α σ : Type*} [Primcodable α] [Primcodable σ] {k : α →. σ}
    (hk : Partrec k) (hdom : ∀ a, (k a).Dom) :
    Computable fun a => (k a).get (hdom a) := by
  have : k = fun a => Part.some ((k a).get (hdom a)) := funext fun a => (Part.some_get _).symm
  unfold Computable
  rw [this] at hk
  exact hk

/-- Two r.e. predicates that together cover everything admit a computable separator: a
computable `P` with `P a → p a` and `¬P a → q a`. -/
theorem exists_computablePred_of_re_cover {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) (hcover : ∀ a, p a ∨ q a) :
    ∃ P : α → Prop, ComputablePred P ∧ ∀ a, (P a → p a) ∧ (¬P a → q a) := by
  have hf : Partrec fun a => (Part.assert (p a) fun _ => Part.some ()).map fun _ => true :=
    Partrec.map hp (Computable.const true).to₂
  have hg : Partrec fun a => (Part.assert (q a) fun _ => Part.some ()).map fun _ => false :=
    Partrec.map hq (Computable.const false).to₂
  obtain ⟨k, hk, H⟩ := Partrec.merge' hf hg
  have hdom : ∀ a, (k a).Dom := fun a => (H a).2.2 <| by
    rcases hcover a with h | h
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr ⟨h, trivial⟩
  refine ⟨fun a => (k a).get (hdom a) = true, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ComputablePred.computable_iff.2 ⟨_, Partrec.computable_get hk hdom, rfl⟩
  · rcases (H a).1 _ (Part.get_mem (hdom a)) with h' | h'
    · simp only [Part.mem_map_iff, Part.mem_assert_iff] at h'
      obtain ⟨_, ⟨hpa, _⟩, _⟩ := h'
      exact hpa
    · simp only [Part.mem_map_iff, Part.mem_assert_iff] at h'
      obtain ⟨_, ⟨_, _⟩, h''⟩ := h'
      rw [h] at h''
      exact absurd h'' (by decide)
  · rcases (H a).1 _ (Part.get_mem (hdom a)) with h' | h'
    · simp only [Part.mem_map_iff, Part.mem_assert_iff] at h'
      obtain ⟨_, ⟨_, _⟩, h''⟩ := h'
      exact absurd h''.symm h
    · simp only [Part.mem_map_iff, Part.mem_assert_iff] at h'
      obtain ⟨_, ⟨hqa, _⟩, _⟩ := h'
      exact hqa

/-- An r.e. predicate on `ℕ` is "halts on input `0`" along a computable map to codes. -/
theorem REPred.exists_code_map {L : ℕ → Prop} (hL : REPred L) :
    ∃ g : ℕ → Code, Computable g ∧ ∀ n, ((g n).eval 0).Dom ↔ L n := by
  let h : ℕ →. ℕ := fun m =>
    (Part.assert (L m.unpair.1) fun _ => Part.some ()).map fun _ => 0
  have hh : Partrec h :=
    Partrec.map (hL.comp (Computable.fst.comp Computable.unpair)) (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hh)
  refine ⟨fun n => curry c n,
    (Primrec₂.to_comp primrec₂_curry).comp (Computable.const c) Computable.id, fun n => ?_⟩
  rw [eval_curry, hc]
  simp only [h, Nat.unpair_pair, Part.map_Dom, Part.assert]
  exact ⟨fun ⟨hl, _⟩ => hl, fun hl => ⟨hl, trivial⟩⟩

/-! ### Semicomputability at a fixed threshold -/

/-- `1/2 < ω*` is r.e., given lower semicomputability of the entangled value. -/
theorem re_half_lt_qValue (hq : QValueLowerSemicomputable) :
    REPred fun C : CGame => 1 / 2 < C.qValue := by
  have := REPred.comp' hq (Computable.pair Computable.id (Computable.const ((1 : ℕ), (1 : ℕ))))
  refine this.of_eq fun C => ?_
  norm_num

/-- `ω^co < 3/4` is r.e., given upper semicomputability of the commuting-operator value. -/
theorem re_coValue_lt_three_quarters (hco : CoValueUpperSemicomputable) :
    REPred fun C : CGame => C.coValue < 3 / 4 := by
  have := REPred.comp' hco (Computable.pair Computable.id (Computable.const ((3 : ℕ), (3 : ℕ))))
  refine this.of_eq fun C => ?_
  norm_num

/-! ### The consequences -/

/-- Assuming the halting reduction `HaltingReducesToQValueGap`, no algorithm separates games of
entangled value 1 from games of value at most 1/2. -/
theorem no_computable_separation (h : HaltingReducesToQValueGap) (P : CGame → Prop)
    (h1 : ∀ C, C.qValue = 1 → P C) (h2 : ∀ C, C.qValue ≤ 1 / 2 → ¬P C) : ¬ComputablePred P :=
    by
  intro hP
  obtain ⟨f, hf, hfc⟩ := h
  apply ComputablePred.halting_problem 0
  refine (ComputablePred.comp' hP hf).of_eq fun c => ?_
  constructor
  · intro hc
    by_contra hd
    exact h2 _ ((hfc c).2 hd) hc
  · intro hd
    exact h1 _ ((hfc c).1 hd)

/-- Assuming the halting reduction `HaltingReducesToQValueGap`, `1/2 < ω*` is undecidable. -/
theorem not_computablePred_half_lt_qValue (h : HaltingReducesToQValueGap) :
    ¬ComputablePred fun C : CGame => 1 / 2 < C.qValue :=
  no_computable_separation h _ (fun C hC => by rw [hC]; norm_num) fun _ hC => not_lt.2 hC

/-- "MIP* = RE" at the level of computability, assuming the halting reduction
`HaltingReducesToQValueGap` and lower semicomputability of the entangled value: a set of naturals
is recursively enumerable iff it many-one reduces, by a computable map, to the gap problem for the
entangled value (value `1` versus value `≤ 1/2`). No verifier time bounds are stated. -/
theorem re_iff_gap_reducible (h : HaltingReducesToQValueGap) (hq : QValueLowerSemicomputable)
    (L : ℕ → Prop) :
    REPred L ↔ ∃ f : ℕ → CGame, Computable f ∧
      ∀ n, (L n → (f n).qValue = 1) ∧ (¬L n → (f n).qValue ≤ 1 / 2) := by
  constructor
  · intro hL
    obtain ⟨g, hg, hgL⟩ := REPred.exists_code_map hL
    obtain ⟨f, hf, hfc⟩ := h
    refine ⟨fun n => f (g n), hf.comp hg, fun n => ⟨fun hn => ?_, fun hn => ?_⟩⟩
    · exact (hfc _).1 ((hgL n).2 hn)
    · exact (hfc _).2 fun hd => hn ((hgL n).1 hd)
  · rintro ⟨f, hf, hfL⟩
    refine (REPred.comp' (re_half_lt_qValue hq) hf).of_eq fun n => ⟨fun hlt => ?_, fun hn => ?_⟩
    · by_contra hn
      exact absurd ((hfL n).2 hn) (not_le.2 hlt)
    · simp only [(hfL n).1 hn]
      norm_num

/-- Assuming the halting reduction `HaltingReducesToQValueGap`, lower semicomputability of the
entangled value, and upper semicomputability of the commuting-operator value (the NPA hierarchy),
Tsirelson's problem has a negative answer: some game has entangled value strictly below its
commuting-operator value. This is an existential strict gap only; it does not exhibit a game with
commuting-operator value `1` and entangled value `≤ 1/2` as in Theorem 12.10 of the paper. -/
theorem tsirelsonSeparation (h : HaltingReducesToQValueGap) (hq : QValueLowerSemicomputable)
    (hco : CoValueUpperSemicomputable) : TsirelsonSeparation := by
  by_contra hns
  have heq : ∀ C : CGame, C.coValue = C.qValue := fun C =>
    le_antisymm (not_lt.1 fun hlt => hns ⟨C, hlt⟩) (Game.qValue_le_coValue (G := C.toGame))
  obtain ⟨P, hP, hPpq⟩ := exists_computablePred_of_re_cover (re_half_lt_qValue hq)
    (re_coValue_lt_three_quarters hco) fun C => by
      rcases lt_or_ge (1 / 2 : ℝ) C.qValue with hlt | hle
      · exact Or.inl hlt
      · right
        rw [heq]
        linarith
  refine no_computable_separation h P (fun C hC => ?_) (fun C hC hPC => ?_) hP
  · by_contra hn
    have := (hPpq C).2 hn
    rw [heq, hC] at this
    norm_num at this
  · have := (hPpq C).1 hPC
    linarith

end MIPStar
