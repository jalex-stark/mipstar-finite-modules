import FiniteModules.Scanner

/-! Execute a whole flat instruction, and reflect and preserve termination. -/
namespace FiniteModules.Scanner
open Relation MIPStar.Machine Head
variable (P : Flat)

def cells (i : Reg P) (bs : List Bool) : List (Cell P) :=
  bs.map (fun b => (i, some b)) ++ [(i, none)]

def pack (s : Store) (l : List (Reg P)) := l.flatMap (fun i => cells P i (s i.val))

def image (p : PC P) (s : Store) :=
  config P (.inl p) (pack P s (List.finRange (count P))) []

def render (c : Cfg) := image P (address P c.pc) c.st

def modifyBits (op : Instr) (bs : List Bool) :=
  match op with
  | .push _ b => b::bs
  | .pop _ => bs.tail
  | _ => bs

def changed (op : Instr) (s : Store) :=
  Function.update s (port op) (modifyBits op (s (port op)))

lemma cells_step (op : Instr) (i : Reg P) (bs : List Bool) :
    ∃ (x : Cell P) (l : List (Cell P)),
      x.1 = i ∧ x.2 = bs.head? ∧ cells P i bs = x::l ∧
      cells P i (modifyBits op bs) = edit P op x ++ l := by
  cases bs with
  | nil =>
    refine ⟨(i,none),[],rfl,rfl,rfl,?_⟩
    cases op <;> rfl
  | cons b bs =>
    refine ⟨(i,some b),cells P i bs,rfl,rfl,rfl,?_⟩
    cases op <;> rfl

lemma pack_away (s : Store) (op : Instr) (i : Reg P) (hi : i.val = port op)
    (l : List (Reg P)) (h : i ∉ l) :
    pack P (changed op s) l = pack P s l ∧
      ∀ z ∈ pack P s l, z.1.val ≠ port op := by
  induction l with
  | nil => simp [pack]
  | cons j l ih =>
    have neq : j.val ≠ port op := by
      rw [← hi]
      exact fun e => h (List.mem_cons.mpr (.inl (Fin.ext e.symm)))
    obtain ⟨hl,hu⟩ := ih (fun e => h (List.mem_cons.mpr (.inr e)))
    have hj : changed op s j.val = s j.val := Function.update_of_ne neq _ _
    simp only [pack, List.flatMap_cons] at *
    refine ⟨by rw [hj, hl], fun z hz => ?_⟩
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
        exact neq
      · rw [List.mem_singleton.mp hz]
        exact neq
    · exact hu z hz

lemma macrostep (p : PC P) (op : Instr) (hf : fetch P p = op) (ha : op ≠ .halt)
    (i : Reg P) (hi : i.val = port op) (s : Store) :
    TransGen (Step P) (image P p s)
      (image P (destination P p op (s (port op)).head?) (changed op s)) := by
  obtain ⟨l,r,h⟩ := List.append_of_mem (List.mem_finRange i)
  have hd := List.nodup_finRange (count P)
  rw [h] at hd
  have left := pack_away P s op i hi l (fun hin =>
    List.disjoint_of_nodup_append hd hin (by simp))
  have right := pack_away P s op i hi r (List.nodup_cons.mp hd.of_append_right).1
  obtain ⟨x,t,hx,hb,hc,he⟩ := cells_step P op i (s i.val)
  have hi' : changed op s i.val = modifyBits op (s i.val) := by
    rw [hi,changed,Function.update_self]
  have htail : edit P op x ++ (t ++ pack P s r) ≠ [] := by
    rw [← List.append_assoc, ← he]
    simp [cells]
  have step := execute P p op hf ha (pack P s l) x (t ++ pack P s r) left.2
    (hx.symm ▸ hi) htail
  rw [hb] at step
  unfold image
  rw [h, ← hi]
  simp only [pack, List.flatMap_append, List.flatMap_cons] at *
  rw [left.1, right.1, hi', he, hc]
  simpa only [List.append_assoc, List.cons_append] using step

lemma live (c : Cfg) (h : ¬ Halted P c) :
    TransGen (Step P) (render P c) (render P (stepD P c)) := by
  rw [halted_iff, not_or] at h
  obtain ⟨op,hget⟩ := Option.ne_none_iff_exists'.mp h.1
  have hne : op ≠ .halt := fun e => h.2 (e ▸ hget)
  have hi : port op < count P := Nat.lt_succ_of_le (Finset.le_sup
    (f := port) (List.mem_toFinset.mpr (List.mem_of_getElem? hget)))
  have hf : fetch P (address P c.pc) = op := by rw [fetch_address,hget]; rfl
  have m := macrostep P (address P c.pc) op hf hne ⟨port op,hi⟩ rfl c.st
  have hp : (address P c.pc).val = c.pc :=
    min_eq_left (List.getElem?_eq_some_iff.mp hget).choose.le
  cases op with
  | halt => contradiction
  | push r b =>
    simpa [render, stepD, step, hget, destination, changed, modifyBits, port, hp] using m
  | pop r =>
    simpa [render, stepD, step, hget, destination, changed, modifyBits, port, hp] using m
  | branch r l f t =>
    have hc : changed (.branch r l f t) c.st = c.st := by
      simp [changed,modifyBits]
    rw [hc] at m
    cases hs : c.st r with
    | nil => simpa [render, stepD, step, hget, destination, port, hs] using m
    | cons b bs => cases b <;>
        simpa [render, stepD, step, hget, destination, port, hs] using m

lemma stop (c : Cfg) (h : Halted P c) : ∀ v, ¬ Step P (render P c) v := by
  have hf : fetch P (address P c.pc) = .halt := by
    rw [fetch_address]
    rcases (halted_iff P c).mp h with he | he <;> simp [he]
  apply terminal
  intro x y
  cases x <;> simp [delta,hf]

theorem simulation (c : Cfg) :
    (∃ k, HaltsWithin P c k) ↔ Stack.Halt (machine (delta P)) (render P c) := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨render P (run P k c), ?_, stop P _ h⟩
    clear h
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [run_succ]
      by_cases hs : Halted P (run P k c)
      · rwa [stepD_of_halted hs]
      · exact ih.trans (live P _ hs).to_reflTransGen
  · exact reflection (render P) (stepD P) (Halted P) (det _) (live P) c

end FiniteModules.Scanner
