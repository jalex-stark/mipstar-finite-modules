import Support.SosRank
import Support.AxisModel
import Support.StabMatrices

/-! Retain any prescribed finite collection of matrix identities in
all sufficiently large finite subpresentations. -/
noncomputable section
namespace RootWindow
open Sec7 Filter Stabilizer Improve.Bit Sec5 Sec5.Tables
open scoped Classical
variable {S Ω G I C B D : Type} {m : ℕ} [Group G]
    (r : Ω → List (S ⊕ S))

def part (s : Finset Ω) : ↥s → List (S ⊕ S) := fun i => r i.val
abbrev π (s : Finset Ω) := PresentedGroup.mk (Prepared.presentation (part r s))

lemma retain {u : FreeGroup S} (h : u ∈ Prepared.presentation r) :
    ∀ᶠ s : Finset Ω in atTop, π r s u = 1 := by
  obtain ⟨i,rfl⟩ := h
  filter_upwards [eventually_ge_atTop ({i} : Finset Ω)] with s hs
  exact PresentedGroup.one_of_mem (show _ ∈ Prepared.presentation (part r s)
    from ⟨⟨i,hs (Finset.mem_singleton_self _)⟩,rfl⟩)

variable {r} {f : FreeGroup S →* G}
def Full (f : FreeGroup S →* G) (r : Ω → List (S ⊕ S)) :=
  ∀ w, f w = 1 → w ∈ Prepared.presentation r

lemma equal (full : Full f r) {u v : FreeGroup S} (h : f u = f v) :
    ∀ᶠ s : Finset Ω in atTop, π r s u = π r s v := by
  have p := retain r (full (u * v⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel]))
  simpa only [map_mul,map_inv,mul_inv_eq_one] using p

lemma finite_proof {u : FreeGroup S} {n : ℕ}
    (d : Certificate.Derivation (Prepared.presentation r) u n) :
    ∀ᶠ s : Finset Ω in atTop, π r s u = 1 := by
  induction d with
  | one => exact Eventually.of_forall fun s => map_one _
  | rel h => exact retain r h
  | mul _ _ a b =>
    filter_upwards [a,b] with s x y
    rw [map_mul,x,y,one_mul]
  | inv _ a =>
    filter_upwards [a] with s x
    rw [map_inv,x,inv_one]
  | conj g _ a =>
    filter_upwards [a] with s x
    rw [map_mul,map_mul,map_inv,x,mul_one,mul_inv_cancel]

lemma related {u : I → FreeGroup S} {w v : FreeGroup S} (h : Related r u w v) :
    ∀ᶠ s : Finset Ω in atTop, Related (part r s) u w v := by
  obtain ⟨p,h⟩ := h
  obtain ⟨_,d⟩ := Certificate.derive h
  filter_upwards [finite_proof d] with s e
  rw [map_mul,map_inv,mul_inv_eq_one] at e
  exact ⟨p,e⟩

theorem orbit [Fintype S] [Fintype C] {R : Rules (Vec m) C B D (S ⊕ S)}
    (o : Orbit R r) : ∀ᶠ s : Finset Ω in atTop, Nonempty (Orbit R (part r s)) := by
  have k := eventually_all.mpr fun t => eventually_all.mpr fun v =>
    eventually_all.mpr fun h => related (o.constant t v h)
  have l := eventually_all.mpr fun t => eventually_all.mpr fun v =>
    eventually_all.mpr fun h => eventually_all.mpr fun hn => related (o.shear t v h hn)
  filter_upwards [k,l] with s a b
  exact ⟨⟨o.path,o.reaches,o.col,o.fixed,o.linear,o.letters,a,b⟩⟩

end RootWindow
