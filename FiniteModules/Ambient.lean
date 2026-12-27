import FiniteModules.Parabolic
import FiniteModules.Elementary
import FiniteModules.Ozawa

/-! Both certificates on the very same signed lists, including the
stabilizer inclusion into the full presented group. -/
noncomputable section
namespace FiniteModules.AmbientProof
open Published Sec5.Linearize Sec7 Improve.Bit Improve.Bit.Canonical Displacement

variable {m l : ℕ} {S O : Type} {eqs : O → List S × Option (List S)}
    {rel : Fin l → List (Symbols m S)}
    {L : Improve.Bit.System m (Presented eqs) (GroupOf rel)}

abbrev generator (rel : Fin l → List (Symbols m S)) :=
  PresentedGroup.of (rels := Prepared.presentation rel)

lemma gen (rel : Fin l → List (Symbols m S)) :
    Subgroup.closure (Set.range (generator rel)) = ⊤ := by
  apply top_unique
  exact fun g _ => PresentedGroup.generated_by (Prepared.presentation rel)
    (Subgroup.closure (Set.range (generator rel))) (fun i =>
    Subgroup.subset_closure ⟨i,rfl⟩) g

lemma inv (hn : Named L) (s) : (generator rel s)⁻¹ = generator rel s := by
  change (Improve.Bit.gen rel (.inl s))⁻¹ = Improve.Bit.gen rel (.inl s)
  rw [hn,self_inv L s.1.property]

lemma basic (hn : Named L) (b : Fin m) (p : Base S b) :
    (Lower.name L b p).val = generator rel p.val := (hn p.val).symm

variable [Fintype S]

theorem estimate (ej : EJPropertyT) (hl : Long eqs) (hn : Named L) :
    inverseBound (Set.range (generator rel)) (B (Fintype.card S) m) := by
  intro E _ _ _ π hπ x hx ε he hd
  have hw (i j) (ij : i ≠ j) (s) :
      ‖π (L.x i j (coeff eqs s)) x - x‖ ≤ ε :=
    hd _ ⟨(off ij,s),hn (off ij,s)⟩
  obtain ⟨y,hfix,hbound⟩ := block ej hl L hπ x ε he hw
  have hgen (s) : π (generator rel s) y = y := by
    change π (Improve.Bit.gen rel (.inl s)) y = y
    rw [hn,hfix _ _ s.1.property]
  exact (off_bound hx (Lower.fixed_of_generators _ (gen rel) hgen)).trans hbound

theorem certificates (ej : EJPropertyT) (oz : Published.Ozawa)
    (hl : Long eqs) (hm : 5 ≤ m) (a : Index m) (hn : Named L)
    (models : BinaryTable.Models eqs rel) :
    Identity (Prepared.presentation rel) (Decompose.signed (Letter m S))
      (Parameters.μ (Fintype.card S) m) ∧
    Identity (Prepared.presentation rel) (Stabilizer.subgen (test S a))
      (Parameters.ν (Fintype.card S) m) := by
  have hi : Function.Injective (generator rel) := Elementary.distinct L.rank hl models
  constructor
  · unfold Parameters.μ Parameters.invL
    rw [← Parameters.lengthL m S]
    apply OzawaStep.identity oz (generator rel) hi (inv hn) (gen rel)
      (by unfold B; positivity) (estimate ej hl hn) (MonoidHom.id _) _ (fun _ => rfl)
    intro s
    change PresentedGroup.mk _ ((FreeGroup.of s)⁻¹) = generator rel s
    rw [map_inv]
    exact inv hn s
  · let b := a.base
    have inj : Function.Injective (Lower.name L b) := by
      intro p q h
      have he := congrArg Subtype.val h
      rw [basic hn,basic hn] at he
      exact Subtype.ext (hi he)
    have symm (p) : (Lower.name L b p)⁻¹ = Lower.name L b p := by
      apply Subtype.ext
      rw [Subgroup.coe_inv,basic hn,inv hn]
    unfold Parameters.ν Parameters.invP
    rw [← Parameters.lengthP b S]
    have hd : 0 < Parameters.D (Fintype.card S) m := by unfold Parameters.D B; positivity
    apply OzawaStep.identity oz _ inj symm (Lower.generation L b)
      hd (Lower.estimate L b ej hl hm) (Lower.P L b).subtype
    · exact fun p => (basic hn b p).symm
    · intro p
      change PresentedGroup.mk _ ((FreeGroup.of p.val)⁻¹) = (Lower.name L b p).val
      rw [map_inv,basic hn]
      exact inv hn _

end FiniteModules.AmbientProof
