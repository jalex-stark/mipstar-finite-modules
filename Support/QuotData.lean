import Support.QuotPaths
import Support.QuotModel

/-!
The orbit paths, column witnesses and generator identities reduce the
uniform graph theorem to the fixed group presentation. At this stage only
the elementary binary constant subgroup needs a coset computation.
-/
noncomputable section
open Finset Sec5 Sec5.Linearize Sec4.Characters Sec7 Stabilizer
namespace Improve.Bit.Canonical
variable {S O : Type} {m : ℕ} {Λ : Type*} {a : Index m} {eqs : O → List S × Option (List S)}
    {rel : Λ → List (Letter m S ⊕ Letter m S)}
    {L : System m (Presented eqs) (GroupOf rel)}

def Consistent (a : Index m) (rel : Λ → List (Letter m S ⊕ Letter m S)) :=
  ∀ w v : List (Pair m), E a S w = E a S v → pos a rel w = pos a rel v

lemma Named.fixesLetter (h : Named L) (s : Letter m S ⊕ Letter m S)
    (z : Point a rel) (fixes : L.Column (Stabilizer.column col s) z) :
    gen rel s • z = z := by
  cases s with
  | inl g => rw [h g]; exact fixes _ g.1.property _
  | inr g =>
    have hi : gen rel (.inr g) = (gen rel (.inl g))⁻¹ := by
      simp [gen,Decompose.signed]
    rw [hi,h g]
    exact inv_smul_eq_iff.mpr (fixes _ g.1.property _).symm

theorem Named.data (h : Named L) (e : Consistent a rel) :
    ∃ o : Orbit (test S a) rel, Shape o input L := by
  choose w hw using h.reach a
  have hc (c : Pair m) (v : V m) (hv : v ≠ 0) :
      Related rel (subgen (test S a))
        (Decompose.signed _ ((test S a).constant c) * W a S (w v))
        (W a S (w ((test S a).action c v))) := by
    have ne : (test S a).action c v ≠ 0 := by
      let u := RankTail.tr _ _ c.property
      exact fun hn => hv (u.injective (hn.trans (map_zero u).symm))
    have eq : E a S (c::w v) = E a S (w ((test S a).action c v)) := by
      change (test S a).action c (E a S (w v)) = _
      rw [(hw v hv).1,(hw _ ne).1]
    have hword : W a S (c::w v) =
        Decompose.signed _ ((test S a).constant c) * W a S (w v) := by
      simp [W,Stabilizer.word,product]
    rw [← hword]
    exact related _ _ _ _ (e _ _ eq)
  have hs (s : Letter m S ⊕ Letter m S) (v : V m)
      (hk : v (Stabilizer.column col s) = 0) (hv : v ≠ 0) :
      Related rel (subgen (test S a))
        (Decompose.signed _ s * W a S (w v)) (W a S (w v)) := by
    apply related
    rw [map_mul,mul_smul]
    exact h.fixesLetter s (pos a rel (w v)) ((hw v hv).2 _ hk)
  let o : Orbit (test S a) rel := {
    path := w
    reaches := fun v hv => (hw v hv).1
    col := col
    fixed := fun b => if_neg (Ne.symm b.property)
    linear := fun c => ⟨RankTail.tr _ _ c.property,fun _ => rfl⟩
    letters := fun _ _ ij => ⟨off ij,rfl⟩
    constant := hc
    shear := hs }
  exact ⟨o,shape L h o rfl⟩

end Improve.Bit.Canonical
