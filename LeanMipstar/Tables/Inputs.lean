import LeanMipstar.Machine.Computable
import LeanMipstar.Tables.Effective

/-!
# Primitive recursive inputs to the machine in `def:decider`

Use the project's little-endian index representation, including the empty word at index zero.
-/

namespace MIPStar.Tables

open Machine Primrec

/-- Binary index for `def:decider`. Strong recursion looks up the bits of the half-index. -/
theorem primrec_bits : Primrec Nat.bits := by
  let next (ws : List (List Bool)) :=
    cond (decide (ws.length = 0)) [] (ws.length.bodd :: ws.getD ws.length.div2 [])
  have hn : Primrec next := by
    exact Primrec.cond (Primrec.eq.comp list_length (const 0)).decide (const [])
      (list_cons.comp (nat_bodd.comp list_length)
        ((list_getD []).comp .id (nat_div2.comp list_length)))
  have hs : Primrec₂ (fun _ : ℕ => Nat.bits) := by
    refine nat_strong_rec _ (g := fun _ l => some (next l))
      (option_some.comp (hn.comp snd)).to₂ ?_
    intro _ n
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [next]
    have hlt : n.div2 < n := Nat.binaryRec_decreasing (by omega)
    have hne : n.bits ≠ [] := by
      intro he
      have ht := Nat.size_eq_bits_len n
      rw [he, List.length_nil] at ht
      exact absurd (Nat.size_pos.2 h) (by omega)
    have hb : n.bits = n.bodd :: n.div2.bits := by
      rw [Nat.bodd_eq_bits_head, Nat.div2_bits_eq_tail]
      exact (List.cons_head!_tail hne).symm
    have hi : n.div2 < ((List.range n).map Nat.bits).length := by simpa
    simp only [next, List.length_map, List.length_range, List.getD_eq_getElem _ _ hi]
    simpa [h.ne'] using congrArg some hb.symm
  exact hs.comp .id .id

/-- Five-register encoding of `def:decider`, with questions and answers as raw bit strings. -/
theorem primrec_input : Primrec₂ fun n (p : Play) =>
    decInput n p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  exact (list_cons.comp (primrec_bits.comp fst)
    (list_cons.comp (fst.comp snd) (list_cons.comp (fst.comp (snd.comp snd))
      (list_cons.comp (fst.comp (snd.comp (snd.comp snd)))
        (list_cons.comp (snd.comp (snd.comp (snd.comp snd))) (const [])))))).to₂

/-- All four variable inputs truncated to the clock in `def:decider`. For this test all
four strings may be short, even the questions. -/
def probes (t : ℕ) : List Play :=
  (answers t).flatMap fun x => ((answers t).flatMap fun y =>
    ((answers t).flatMap fun a => (answers t).map fun b => (a, b)).map fun z =>
      (y, z)).map fun z => (x, z)

theorem mem_probes (t : ℕ) (x y a b : List Bool) :
    (x, y, a, b) ∈ probes t ↔ x.length ≤ t ∧ y.length ≤ t ∧ a.length ≤ t ∧ b.length ≤ t := by
  simp [probes, List.mem_flatMap, mem_answers]

theorem primrec_probes : Primrec probes :=
  primrec_cross primrec_answers (primrec_cross primrec_answers
    (primrec_cross primrec_answers primrec_answers))

/-- A finite check of all input prefixes in `def:decider`. -/
def within (D : Flat) (n t : ℕ) : Bool :=
  (probes t).all fun p =>
    decide (HaltsWithin D (init (decInput n p.1 p.2.1 p.2.2.1 p.2.2.2)) t)

private theorem primrec_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun i => (f i).all (g i) := by
  refine (list_foldr hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun i => ?_
  induction f i <;> simp [*]

/-- The prefix test for the clock of `def:decider` is primitive recursive, jointly in
program, index and step count. -/
theorem primrec_within : Primrec fun p : Flat × ℕ × ℕ => within p.1 p.2.1 p.2.2 := by
  refine primrec_all (primrec_probes.comp (snd.comp snd)) ?_
  exact (haltsWithin_primrec.comp ((fst.comp fst).pair
    ((primrec_input.comp (fst.comp (snd.comp fst)) snd).pair (snd.comp (snd.comp fst))))).to₂

end MIPStar.Tables
