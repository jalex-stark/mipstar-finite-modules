import Support.QuotOrbit

noncomputable section
open Finset Sec5 Sec5.Linearize Sec4.Characters Sec7 Stabilizer
namespace Improve.Bit.Canonical
variable {S O : Type} {m : ℕ} {Λ : Type*} {a : Index m} {eqs : O → List S × Option (List S)}
    {rel : Λ → List (Letter m S ⊕ Letter m S)}
    {L : System m (Presented eqs) (GroupOf rel)}

lemma Named.fill (h : Named L) (a : Index m) (p : Fin m) (T : Finset (Fin m)) (hp : p ∉ T) :
    ∃ w, E a S w = RankTail.mask p T ∧
      ∀ k, k ≠ p → k ∉ T → L.Column k (pos a rel w) := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨w,hw,hc⟩ := h.pivot a p
    exact ⟨w,by rw [hw]; funext k; simp [coord,RankTail.mask,eq_comm],fun k kp _ => hc k kp⟩
  | @insert i T hi ih =>
    obtain ⟨pi,hp⟩ := not_or.mp (mt mem_insert.mpr hp)
    obtain ⟨w,hw,hc⟩ := ih hp
    refine ⟨off (Ne.symm pi) :: w,?_,?_⟩
    · change RankTail.transv i p (E a S w) = _
      rw [hw]
      funext k
      by_cases hk : k = i
      · subst k
        simp [RankTail.transv_apply,RankTail.mask,Ne.symm pi,hi]
      · simp [RankTail.transv_apply,RankTail.mask,hk,Ne.symm hk]
    · intro k kp hk
      rw [h.next]
      obtain ⟨ki,kt⟩ := not_or.mp (mt mem_insert.mpr hk)
      exact L.preserve (Ne.symm pi) (Ne.symm ki) (hc k kp kt)

theorem Named.reach (h : Named L) (a : Index m) (v : V m) :
    ∃ w, v ≠ 0 → E a S w = v ∧ ∀ k, v k = 0 → L.Column k (pos a rel w) := by
  by_cases hv : v = 0
  · exact ⟨[],fun hn => (hn hv).elim⟩
  obtain ⟨p,hp⟩ : ∃ p, v p = 1 := by
    by_contra! hn
    exact hv (funext fun k => (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ (hn k))
  let T := (univ.erase p).filter (fun i => v i = 1)
  have mem (k) : k ∈ T ↔ k ≠ p ∧ v k = 1 := by simp [T]
  obtain ⟨w,hw,hc⟩ := h.fill a p T (by simp [mem])
  refine ⟨w,fun _ => ⟨?_,?_⟩⟩
  · rw [hw]
    funext k
    by_cases kp : k = p
    · subst k; simp [RankTail.mask,hp]
    simp only [RankTail.mask,mem,kp,ne_eq,not_false_eq_true,true_and,false_or]
    exact (by decide : ∀ y : ZMod 2, (if y = 1 then 1 else 0) = y) _
  · intro k hk
    exact hc k (by rintro rfl; simp_all) (by simp [mem,hk])

end Improve.Bit.Canonical
