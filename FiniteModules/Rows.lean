import FiniteModules.Emit

/-! The nested loops enumerate exactly the dependent sum of all final
sign and multiplication rows, with the original left-to-right order of
the signed letters. -/
noncomputable section
namespace FiniteModules.Packet
open Wire Gadget Addresses

variable {L : Type} [Fintype L] (l : File L)
abbrev words := Words.system (read l)
abbrev equations := Words.binary (read l)

def idx : Word.Index (words l) → ℕ
  | .inl e => stepId e.val 0
  | .inr ⟨e,i⟩ => stepId e.val (i.val+1)

def varId : Word.Label (words l) → ℕ
  | .inl x => oldId x
  | .inr ⟨e,i⟩ => auxId e.val i.val

omit [Fintype L] in
private theorem steps {e f : Idx l} {i : Fin (words l e).letters.length}
    {j : Fin (words l f).letters.length} (h : e.val = f.val) (eq : i.val = j.val) :
    (⟨e,i⟩ : Word.Aux (words l)) = ⟨f,j⟩ := by
  have := Fin.ext h
  subst f
  rw [show i = j from Fin.ext eq]

omit [Fintype L] in
theorem idx_inj : Function.Injective (idx l) := by
  rintro (e|⟨e,i⟩) (f|⟨f,j⟩) h
  · exact congrArg Sum.inl (Fin.ext (Prod.mk.inj (Encodable.encode_injective h)).1)
  · have he := Prod.mk.inj (Encodable.encode_injective h)
    exact (Nat.succ_ne_zero _ he.2.symm).elim
  · have he := Prod.mk.inj (Encodable.encode_injective h)
    exact (Nat.succ_ne_zero _ he.2).elim
  · have he := Prod.mk.inj (Encodable.encode_injective h)
    exact congrArg Sum.inr (steps l he.1 (Nat.succ.inj he.2))

theorem varId_inj : Function.Injective (varId l) := by
  rintro (x|⟨e,i⟩) (y|⟨f,j⟩) h
  · have he := Sum.inl.inj (Encodable.encode_injective h)
    exact congrArg Sum.inl ((Fintype.equivFin _).injective (Fin.ext he))
  · have he := Encodable.encode_injective h
    contradiction
  · have he := Encodable.encode_injective h
    contradiction
  · have he := Prod.mk.inj (Sum.inr.inj (Encodable.encode_injective h))
    exact congrArg Sum.inr (steps l he.1 he.2)

def address := number (equations l) (idx l) (varId l)

theorem address_inj : Function.Injective (address l) :=
  Addresses.injective _ (idx_inj l) (varId_inj l)

omit [Fintype L] in
lemma site_kind (e : Idx l) (i : ℕ) :
    kind (Word.site (words l) e i) = nextKind i (words l e).letters.length := by
  unfold Word.site nextKind
  split <;> simp_all [kind]

lemma site_value (e : Idx l) (i : ℕ) :
    value (varId l) (name (Word.site (words l) e i)) =
      nextArg e.val i (words l e).letters.length := by
  unfold Word.site nextArg
  split <;> simp_all [name,value,varId]

omit [Fintype L] in
lemma old_kind (t : Term L) : kind (Word.old (words l) t) = kind t := by
  cases t <;> rfl

lemma old_value (t : Term L) :
    value (varId l) (name (Word.old (words l) t)) = oldArg t := by
  cases t <;> rfl

abbrev output := Template.row (equations l) (idx l) (varId l)

lemma out_last (e : Idx l) : output l (.inl e) = last e.val (read l e) := by
  simp only [output,Template.row,equations,Words.binary,← show words l = Words.system (read l) from rfl,
    Word.split,shape,args,site_kind,site_value]
  rfl

lemma out_mul (e : Idx l) (i : Fin (words l e).letters.length) :
    output l (.inr ⟨e,i⟩) = mul e.val (read l e) i.val := by
  simp only [output,Template.row,equations,Words.binary,← show words l = Words.system (read l) from rfl,
    Word.split,shape,args,site_kind,site_value,old_kind,old_value,mul,
    List.getD_eq_getElem _ _ (show i.val < (letters (read l e)).length from i.isLt)]
  rfl

lemma mem_emit (e : Idx l) (z : Play) :
    z ∈ emit e.val (read l e) ↔
    z ∈ output l (.inl e) ∨ ∃ i, z ∈ output l (.inr ⟨e,i⟩) := by
  rw [emit,List.mem_append,out_last,List.mem_flatMap]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,hi,hz⟩
    refine ⟨⟨i,List.mem_range.mp hi⟩,?_⟩
    rw [out_mul]
    exact hz
  · rintro ⟨i,hi⟩
    rw [out_mul] at hi
    exact ⟨i.val,List.mem_range.mpr i.isLt,hi⟩

theorem rows (z : Play) : z ∈ bans l ↔ ∃ e, z ∈ output l e := by
  rw [bans,List.mem_flatMap]
  constructor
  · rintro ⟨e,he,h⟩
    have ht := List.mem_range.mp he
    rw [List.getD_eq_getElem _ _ ht] at h
    rcases (mem_emit l ⟨e,ht⟩ z).mp h with hz|⟨i,hi⟩
    · exact ⟨.inl ⟨e,ht⟩,hz⟩
    · exact ⟨.inr ⟨⟨e,ht⟩,i⟩,hi⟩
  · rintro ⟨e|⟨e,i⟩,h⟩
    · refine ⟨e.val,List.mem_range.mpr e.isLt,?_⟩
      rw [List.getD_eq_getElem _ _ e.isLt]
      exact (mem_emit l e z).mpr (.inl h)
    · refine ⟨e.val,List.mem_range.mpr e.isLt,?_⟩
      rw [List.getD_eq_getElem _ _ e.isLt]
      exact (mem_emit l e z).mpr (.inr ⟨i,h⟩)

theorem exact_table :
    Comparison.Lists (Words.compile (read l) (law l)) (address l) Template.labels (bans l) :=
  Template.lists _ _ _ _ _ (rows l)

end FiniteModules.Packet
