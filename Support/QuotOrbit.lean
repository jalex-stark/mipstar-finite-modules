import Support.QuotParabolic

/-! Paths reaching all nonzero vectors, chosen so that the corresponding
cosets are fixed on every vanishing column. -/
noncomputable section
open Finset Sec5 Sec5.Linearize Sec4.Characters Sec7 Stabilizer
namespace Improve.Bit.Canonical
variable {S O : Type} {m : ℕ} {Λ : Type*} {a : Index m} {eqs : O → List S × Option (List S)}
    {rel : Λ → List (Letter m S ⊕ Letter m S)}
    {L : System m (Presented eqs) (GroupOf rel)}

lemma Named.next (h : Named L) (a : Index m) (c : Pair m) (w : List (Pair m)) :
    pos a rel (c :: w) = L.x c.val.1 c.val.2 1 • pos a rel w := by
  have e : W a S (c :: w) = Decompose.signed _ (.inl (c,none)) * W a S w := by
    simp [W, Stabilizer.word,product,test]
  rw [pos,e,map_mul,mul_smul]
  exact congrArg (· • pos a rel w) (h (c,none))

lemma pos_nil (a : Index m) (rel : Λ → List (Letter m S ⊕ Letter m S)) :
    pos a rel [] = base a rel := by simp [pos,W,Stabilizer.word,product]

lemma step_zero {i j : Fin m} (v : V m) (hv : v j = 0) : RankTail.transv i j v = v := by
  funext k
  simp [RankTail.transv_apply,hv]

lemma Named.pivot (h : Named L) (a : Index m) (p : Fin m) :
    ∃ w, E a S w = coord p ∧ ∀ k, k ≠ p → L.Column k (pos a rel w) := by
  by_cases pb : p = a.base
  · subst p
    exact ⟨[],rfl,by rw [pos_nil]; exact h.column a⟩
  refine ⟨[off pb,off (Ne.symm pb),off pb],?_,?_⟩
  · change RankTail.transv p a.base (RankTail.transv a.base p
      (RankTail.transv p a.base (coord a.base))) = coord p
    funext i
    by_cases ip : i = p
    · subst i
      simp [RankTail.transv_apply,coord,pb,Ne.symm pb,show (1:ZMod 2) + 1 = 0 by decide]
    by_cases ib : i = a.base
    · subst i
      simp [RankTail.transv_apply,coord,pb,Ne.symm pb,show (1:ZMod 2) + 1 = 0 by decide]
    simp [RankTail.transv_apply,coord,Ne.symm ip,Ne.symm ib]
  · rw [h.next,h.next,h.next,pos_nil]
    intro k kp
    have e := L.exchange binary pb (h.column a) kp
    rw [System.swap,mul_smul,mul_smul] at e
    exact e
