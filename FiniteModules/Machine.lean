import FiniteModules.Clock
import FiniteModules.Simulation

/-! A finite simulation with explicitly computable starts. -/
noncomputable section
namespace FiniteModules
open MIPStar.Machine
open Nat.Partrec (Code)
open Scanner Head

open Primrec in
/-- The binary digits of the input are primitive recursive.
Strong recursion on the half-index, as in LeanMipstar/Tables/Inputs.lean,
using only Mathlib's general computability API. -/
theorem digits_primrec : Primrec Nat.bits := by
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

variable (P : Flat)
def zeroReg : Reg P := ⟨0, Nat.succ_pos _⟩

def start (c : Code) := render P (init [Nat.bits (Encodable.encode c)])

lemma initial_pack (bs : List Bool) :
    pack P (init [bs]).st (List.finRange (count P)) =
      bs.map (fun b => (zeroReg P, some b)) ++
      pack P (init [[]]).st (List.finRange (count P)) := by
  let i := zeroReg P
  obtain ⟨l,r,h⟩ := List.append_of_mem (List.mem_finRange i)
  have hd := List.nodup_finRange (count P)
  rw [h] at hd
  have first : l = [] := by
    have eq := congrArg List.head? h
    cases l with
    | nil => rfl
    | cons a l =>
      have he : i = a := by
        simpa [count, List.finRange_succ, i, zeroReg] using eq
      exact False.elim (List.disjoint_of_nodup_append hd
        (show i ∈ a::l by simp [he]) (by simp))
  subst l
  simp only [List.nil_append] at h hd
  have hr : i ∉ r := (List.nodup_cons.mp hd).1
  have same : pack P (init [bs]).st r = pack P (init [[]]).st r := by
    apply List.flatMap_congr
    intro j hj
    have ne : j.val ≠ 0 := fun e => hr ((show j = i from Fin.ext e) ▸ hj)
    cases hv : j.val with
    | zero => contradiction
    | succ k => simp [init, List.getD]
  rw [h]
  change cells P i bs ++ pack P (init [bs]).st r = _ ++ (cells P i [] ++ pack P (init [[]]).st r)
  rw [same]
  simp [cells, i, List.append_assoc]

theorem numbered : Numbered (fun c => Stack.input (start P c)) := by
  let T := Stack.Letter (Option (Cell P)) (Control P)
  let f : T → ℕ := fun t => (Fintype.equivFin T t).val
  have inj : Function.Injective f :=
    fun _ _ h => (Fintype.equivFin T).injective (Fin.ext h)
  let bit : Bool → ℕ := fun b => f (.l (some (zeroReg P, some b)))
  let pre := f .B :: ((pack P (init [[]]).st (List.finRange (count P))).reverse.map
    (fun x => f (.l (some x))))
  let post := [f (.r none), f .C, f (.q (.inl (address P 0)))]
  have hbit : Primrec bit := by
    exact (Primrec.cond Primrec.id (Primrec.const (bit true))
      (Primrec.const (bit false))).of_eq (fun b => by cases b <;> rfl)
  have hl : Primrec (fun c : Code => (Nat.bits (Encodable.encode c)).reverse) :=
    Primrec.list_reverse.comp (digits_primrec.comp Primrec.encode)
  have hb : Primrec (fun c : Code => (Nat.bits (Encodable.encode c)).reverse.map bit) :=
    Primrec.list_map hl (hbit.comp Primrec.snd).to₂
  refine ⟨f,inj,?_⟩
  apply (Primrec.list_append.comp (Primrec.const pre)
    (Primrec.list_append.comp hb (Primrec.const post))).to_comp.of_eq
  intro c
  simp [pre, post, bit, start, render, image, config, state, Stack.input, Stack.word,
    initial_pack P (Nat.bits (Encodable.encode c)), List.map_reverse, List.append_assoc, Function.comp_def]
  rfl

theorem flat_compiler : FlatCompiler := by
  intro U
  classical
  exact ⟨Option (Cell U),Control U,Edge (delta U),inferInstance,inferInstance,inferInstance,
    machine (delta U),start U,det _,numbered U,
    fun c => simulation U (init [Nat.bits (Encodable.encode c)])⟩

theorem clock_reduction :
    ∃ (X Q E : Type) (_ : Fintype X) (_ : Fintype Q) (_ : Fintype E)
      (M : Stack.Machine X Q E) (v : Code → Stack.Core X Q),
      Numbered (fun c => Stack.input (v c)) ∧
      ∀ c, (c.eval 0).Dom ↔ Sec5.Linearize.ModuleDetected (Stack.rel M) (Stack.input (v c)) :=
  universal_clock flat_compiler

end FiniteModules
