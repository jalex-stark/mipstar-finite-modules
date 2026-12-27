import LeanMipstar.Answers

/-!
# Numbering the alphabets in `def:normal-game`

Use lexicographic order at each length, with shorter answers first. In particular the empty
answer is always number zero, and leading zeroes never identify strings of different lengths.
The same numbering works for mathematical samplers over any field of cardinality two.
-/

namespace MIPStar.Tables

/-- All binary words of a fixed length, for the questions and seeds in `def:normal-game`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | s + 1 => (words s).map (false :: ·) ++ (words s).map (true :: ·)

/-- All answers of length at most the bound in `def:normal-game`. -/
def answers : ℕ → List (List Bool)
  | 0 => [[]]
  | t + 1 => answers t ++ words (t + 1)

theorem mem_words (s : ℕ) (w : List Bool) : w ∈ words s ↔ w.length = s := by
  induction s generalizing w with
  | zero => simp [words]
  | succ s ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem mem_answers (t : ℕ) (w : List Bool) : w ∈ answers t ↔ w.length ≤ t := by
  induction t with
  | zero => simp [answers]
  | succ t ih =>
    rw [answers, List.mem_append, ih, mem_words]
    omega

theorem nodup_words (s : ℕ) : (words s).Nodup := by
  induction s with
  | zero => simp [words]
  | succ s ih =>
    rw [words, List.nodup_append]
    refine ⟨ih.map (by simp [Function.Injective]), ih.map (by simp [Function.Injective]), ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    simp

theorem nodup_answers (t : ℕ) : (answers t).Nodup := by
  induction t with
  | zero => simp [answers]
  | succ t ih =>
    rw [answers, List.nodup_append]
    refine ⟨ih, nodup_words _, ?_⟩
    rintro a ha b hb rfl
    have h := (mem_answers _ _).mp ha
    have h' := (mem_words _ _).mp hb
    omega

theorem length_words (s : ℕ) : (words s).length = 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [words, ih, pow_succ, mul_two]

theorem length_answers (t : ℕ) : (answers t).length + 1 = 2 ^ (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [answers, List.length_append, length_words, pow_succ _ (t + 1)]
    omega

/-- A finite alphabet in `def:normal-game` and a lossless labelling by its list of words. -/
structure Alphabet (α : Type) (l : List (List Bool)) where
  code : α → List Bool
  inj : Function.Injective code
  nodup : l.Nodup
  mem : ∀ w, w ∈ l ↔ ∃ x, code x = w

namespace Alphabet

variable {α : Type} {l : List (List Bool)} (E : Alphabet α l)

theorem code_mem (a : α) : E.code a ∈ l := (E.mem _).mpr ⟨a, rfl⟩

/-- The index of a word in the table, for the alphabet of `def:normal-game`. -/
noncomputable def index : α ≃ Fin l.length := by
  let f : α → Fin l.length := fun a => ⟨l.idxOf (E.code a),
    List.idxOf_lt_length_of_mem (E.code_mem a)⟩
  have h (x : α) : l.get (f x) = E.code x := List.idxOf_get _
  refine Equiv.ofBijective f ⟨fun x y hxy => E.inj ?_, ?_⟩
  · rw [← h, ← h, hxy]
  · intro i
    obtain ⟨a, ha⟩ := (E.mem _).mp (List.getElem_mem i.isLt)
    refine ⟨a, Fin.ext ?_⟩
    change l.idxOf (E.code a) = i.val
    rw [ha, E.nodup.idxOf_getElem]

theorem index_val (a : α) : (E.index a).val = l.idxOf (E.code a) := rfl

theorem idxOf_eq (x y : α) : l.idxOf (E.code x) = l.idxOf (E.code y) ↔ x = y :=
  Fin.val_inj.trans E.index.injective.eq_iff

/-- The list sum counts each seed of `def:sampler-sample` exactly once. -/
theorem sum_map [Fintype α] (f : List Bool → ℕ) :
    (l.map f).sum = ∑ a, f (E.code a) := by
  have h (a : α) : l.get (E.index a) = E.code a := List.idxOf_get _
  let g (i : Fin l.length) := f (l.get i)
  have hg : List.ofFn g = l.map f := List.ofFn_getElem_eq_map l f
  rw [← hg, Fin.sum_ofFn, ← E.index.sum_comp g]
  exact Finset.sum_congr rfl fun a _ => congrArg f (h a)

end Alphabet

/-- The variable-length answer alphabet in `def:normal-game`. -/
def replies (t : ℕ) : Alphabet (Ans t) (answers t) where
  code := Ans.toList
  inj := Typed.detAnsToList_injective
  nodup := nodup_answers t
  mem w := by
    rw [mem_answers]
    constructor
    · intro hw
      exact ⟨⟨⟨w.length, by omega⟩, fun i => w[i.val]'i.isLt⟩, List.ofFn_getElem w⟩
    · rintro ⟨a, rfl⟩
      exact Typed.length_ansToList a

end MIPStar.Tables
