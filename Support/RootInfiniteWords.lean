import Support.QuotModel

/-! A pointwise hypothesis on an arbitrary indexed family of relators
suffices for the action on the bit quotient. Each relator is handled
on its singleton presentation. Only a finite derivation then enters
the equality for any given pair of words. -/
noncomputable section
open Filter Topology Sec5 Sec5.Selected Sec5.Tables Sec7 Sec7.BinTransport
namespace Improve.Bit
variable {ι G Λ : Type} {f : Filter ι} {q : ι → Sample G}
    {rel : Λ → List (G ⊕ G)}

lemma free_one (a : Space f q) : free f (1 : FreeGroup G) a = a := by
  obtain ⟨x,rfl⟩ := onto f a
  simp only [free_read,Stabilizer.act_one]

theorem Holds.relator (h : Holds f q rel) (w : FreeGroup G)
    (hw : w ∈ Prepared.presentation rel) (a : Space f q) : free f w a = a := by
  obtain ⟨l,hl⟩ := hw
  let r := fun _ : Unit => rel l
  have hr : Holds f q r := fun _ => h l
  have mem : w ∈ Prepared.presentation r := ⟨(),hl⟩
  have one : PresentedGroup.mk (Prepared.presentation r) w = 1 :=
    PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure mem)
  rw [← hr.on_word,one,← map_one (PresentedGroup.mk (Prepared.presentation r)),
    hr.on_word,free_one]

theorem Holds.derived (h : Holds f q rel) {w : FreeGroup G} {k : ℕ}
    (d : Certificate.Derivation (Prepared.presentation rel) w k) :
    ∀ a : Space f q, free f w a = a := by
  induction d with
  | one => exact free_one
  | rel hr => exact h.relator _ hr
  | mul _ _ i j => intro a; rw [free_mul,j,i]
  | @inv u m _ i =>
    intro a
    have z := free_mul f u⁻¹ u a
    rw [inv_mul_cancel,free_one,i] at z
    exact z.symm
  | conj g _ i =>
    intro a
    rw [free_mul,free_mul,i,← free_mul,mul_inv_cancel,free_one]

theorem Holds.word_eq (h : Holds f q rel) {u v : FreeGroup G}
    (e : PresentedGroup.mk (Prepared.presentation rel) u =
      PresentedGroup.mk (Prepared.presentation rel) v)
    (a : Space f q) : free f u a = free f v a := by
  obtain ⟨k,hk⟩ := Certificate.derive e
  have t := h.derived hk (free f v a)
  rwa [← free_mul,mul_assoc,inv_mul_cancel,mul_one] at t

theorem Holds.infinite_on_word (h : Holds f q rel) (w : FreeGroup G) (a : Space f q) :
    move f rel (PresentedGroup.mk (Prepared.presentation rel) w) a = free f w a :=
  h.word_eq ((PresentedGroup.mk_surjective (Prepared.presentation rel) _).choose_spec) a

theorem Holds.infinite_mul (h : Holds f q rel) (g u : GroupOf rel) (a : Space f q) :
    move f rel (g*u) a = move f rel g (move f rel u a) := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ g
  obtain ⟨v,rfl⟩ := PresentedGroup.mk_surjective _ u
  rw [← map_mul,h.infinite_on_word,h.infinite_on_word,h.infinite_on_word,free_mul]

theorem Holds.infinite_letter (h : Holds f q rel) (s : G ⊕ G) (a : Bits q) :
    move f rel (gen rel s) (read f a) =
      read (q := q) f (fun i => push (permutations (q i).τ s) (a i)) := by
  simp only [gen,h.infinite_on_word,free_read,Stabilizer.act_letter]

end Improve.Bit
