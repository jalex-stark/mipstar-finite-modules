import LeanMipstar.Diagonal.Serialize
import LeanMipstar.Machine.Poly.NatMul
import LeanMipstar.Tables.Output

/-!
# Effective tree encodings

The polynomial-time machine model operates on serialized trees, while Mathlib computability is
stated for numbered descriptions. We verify this change of representation.
-/

namespace MIPStar.Diagonal

open Machine Primrec

/-- Compatibility of the tree encoding with the numbering in `\label{thm:halting}`.
Only the forward map is needed. Injectivity allows an effective inverse on the range. -/
class Serializable (α : Type) [Primcodable α] [DEnc α] : Prop where
  write : Primrec fun a : α => (toDat a).ser

variable {α β : Type} [Primcodable α] [Primcodable β] [DEnc α] [DEnc β]

instance : Serializable Bool := ⟨dom_bool _⟩
instance : Serializable Unit := ⟨(const [false]).of_eq fun _ => rfl⟩

theorem primrec_ser (α : Type) [Primcodable α] [DEnc α] [Serializable α] :
    Primrec fun a : α => (toDat a).ser := Serializable.write

instance [Serializable α] [Serializable β] : Serializable (α × β) :=
  ⟨list_cons.comp (const true) (list_append.comp ((primrec_ser α).comp fst)
    ((primrec_ser β).comp snd))⟩

instance [Serializable α] [Serializable β] : Serializable (α ⊕ β) := by
  have hl : Primrec fun p : (α ⊕ β) × α => (toDat (Sum.inl p.2 : α ⊕ β)).ser :=
    list_append.comp (const [true, false]) ((primrec_ser α).comp snd)
  have hr : Primrec fun p : (α ⊕ β) × β => (toDat (Sum.inr p.2 : α ⊕ β)).ser :=
    list_append.comp (const [true, true, false, false]) ((primrec_ser β).comp snd)
  exact ⟨(sumCasesOn Primrec.id hl.to₂ hr.to₂).of_eq fun p => by cases p <;> rfl⟩

instance [Serializable α] : Serializable (List α) := by
  let tag := fun a : α => true :: (toDat a).ser
  have htag : Primrec tag := list_cons.comp (const true) (primrec_ser α)
  have h : Primrec fun l : List α => l.flatMap tag :=
    list_flatMap Primrec.id (htag.comp snd).to₂
  refine ⟨(list_append.comp h (const [false])).of_eq ?_⟩
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.append_assoc, ih, toDat_listCons, Dat.ser_cons]
    rfl

instance : Serializable ℕ := ⟨(primrec_ser (List Bool)).comp Tables.primrec_bits⟩

open Encodable in
private def tryDecode (β : Type) [Primcodable β] [DEnc β] (w : List Bool) (n : ℕ) : Option β :=
  (@decode β _ n).bind fun b => if (toDat b).ser = w then some b else none

private theorem decode_ser (b : β) :
    b ∈ Nat.rfindOpt (tryDecode β (toDat b).ser) := by
  have hdom : (Nat.rfindOpt (tryDecode β (toDat b).ser)).Dom := by
    exact Nat.rfindOpt_dom.mpr
      ⟨Encodable.encode b, b, by simp [tryDecode, Encodable.encodek]⟩
  obtain ⟨b', hb'⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb'
  unfold tryDecode at hn
  obtain ⟨a, _, he⟩ := Option.mem_bind_iff.mp hn
  split at he
  · rename_i h
    have e : a = b := DEnc.toDat_injective (Dat.ser_injective h)
    subst a
    obtain rfl := Option.mem_some_iff.mp he
    exact hb'
  · simp at he

private theorem primrec_tryDecode (β : Type) [Primcodable β] [DEnc β] [Serializable β] :
    Primrec₂ (tryDecode β) := by
  have h : Primrec fun p : (List Bool × ℕ) × β =>
      if (toDat p.2).ser = p.1.1 then some p.2 else none :=
    Primrec.ite (Primrec.eq.comp ((primrec_ser β).comp snd) (fst.comp fst))
      (option_some.comp snd) (const none)
  exact (option_bind (Primrec.decode.comp snd) h.to₂).to₂

variable [Serializable α] [Serializable β]

/-- Every polynomial-time function on compatible descriptions is computable in the sense
of `\label{thm:halting}`. No complexity guarantee for the inverse numbering is needed. -/
theorem computable_of_polyTime {f : α → β} (hf : PolyTime f) : Computable f := by
  obtain ⟨P, c, hp⟩ := hf.flat_init
  have hin : Computable fun x : α => [(toDat x).ser] :=
    (list_cons.comp (primrec_ser α) (const [])).to_comp
  have hout : Computable fun x : α => (toDat (f x)).ser := by
    refine (Tables.computable_result (Computable.const P) hin
      (fun x => time_lt_top_iff.mpr ⟨_, (hp x).1⟩)).of_eq fun x => ?_
    exact (Tables.result_eq (hp x).1).trans (hp x).2
  exact ((Partrec.rfindOpt (primrec_tryDecode β).to_comp).comp hout).of_eq_tot
    fun x => decode_ser (f x)

end MIPStar.Diagonal
