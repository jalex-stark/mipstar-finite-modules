import Support.QuotCanonical
import Support.QuotColumns

/-! Every root in a column different from the exceptional one fixes
the initial coset, by induction on the ring coefficient. -/
noncomputable section
open Sec5 Sec5.Linearize Sec4.Characters Sec7 Stabilizer
namespace Improve.Bit.Canonical
variable {S O : Type} {m : ℕ} {Λ : Type*} {a : Index m} {eqs : O → List S × Option (List S)}
    {rel : Λ → List (Letter m S ⊕ Letter m S)}
    {L : System m (Presented eqs) (GroupOf rel)}

lemma binary (r : Presented eqs) : r + r = 0 := by
  have z := congrArg (algebraMap (ZMod 2) (Presented eqs))
    (by decide : (1 : ZMod 2) + 1 = 0)
  rw [map_add,map_one,map_zero] at z
  simpa only [add_mul,one_mul,zero_mul] using congrArg (· * r) z

theorem letter_fixed (g : Letter m S) (hg : col g ≠ a.base) :
    gen rel (.inl g) • base a rel = base a rel := by
  have hm : gen rel (.inl g) ∈ parabolic a rel := by
    refine ⟨[.inl ⟨g,hg⟩],?_⟩
    simp only [product,List.map_singleton,List.prod_singleton]
    rfl
  change ((gen rel (.inl g) * 1 : GroupOf rel) : Point a rel) = ↑(1 : GroupOf rel)
  rw [mul_one]
  symm
  exact QuotientGroup.eq.mpr (by simpa using hm)

theorem Named.column (h : Named L) (a : Index m) (k : Fin m) (hk : k ≠ a.base) :
    L.Column k (base a rel) := by
  let P (r : Presented eqs) := ∀ i j : Fin m, i ≠ j → j ≠ a.base →
    L.x i j r • base a rel = base a rel
  have unit : P 1 := by
    intro i j ij hj
    have e := letter_fixed (rel := rel) (a := a) (off ij,none) hj
    rw [h _] at e
    exact e
  have hs (s : S) : P (monomial eqs [s]) := by
    intro i j ij hj
    have e := letter_fixed (rel := rel) (a := a) (off ij,some s) hj
    rw [h _] at e
    exact e
  intro l lk r
  suffices P r from this l k lk hk
  apply generators P _ unit hs _ _ r
  · intro i j ij hj
    have e := L.root_add ij 0 1
    rw [zero_add] at e
    have t := congrArg (· • base a rel) e
    dsimp only at t
    rw [mul_smul, unit i j ij hj] at t
    exact t.symm
  · intro x y hx hy i j ij hj
    rw [L.root_add ij,mul_smul,hy i j ij hj,hx i j ij hj]
  · intro x y hx hy i j ij hj
    have num : ({i,j,a.base} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      have h₁ := Finset.card_insert_le i ({j,a.base} : Finset (Fin m))
      have h₂ := Finset.card_insert_le j ({a.base} : Finset (Fin m))
      rw [Finset.card_singleton] at h₂
      have := L.rank
      omega
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card num
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    have c := L.chain_act (Ne.symm ht.1) ht.2.1 ij x y (base a rel)
    rw [hx i t (Ne.symm ht.1) ht.2.2,hy t j ht.2.1 hj,hx i t (Ne.symm ht.1) ht.2.2] at c
    exact c.symm

end Improve.Bit.Canonical
