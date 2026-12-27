import Support.TailOrbit

/-! Every nonzero functional can be reached from a coordinate by at most
m elementary steps. This construction is uniform over the entire family. -/
noncomputable section
open Finset Sec4.Characters Sec5.Tables Sec5.Selected Sec7.BinTransport
namespace RankTail
variable {m : ℕ} {G : Type} {q : Sample G} {A : Fam q m → Prop} {ε : ℝ}

def mask (p : Fin m) (T : Finset (Fin m)) : V m :=
  fun k => if k = p ∨ k ∈ T then 1 else 0

theorem fill (h : Constants q A ε) (p : Fin m) (T : Finset (Fin m)) (hp : p ∉ T) :
    Carry q A (coord p) (mask p T) (T.card*ε) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [show mask p ∅ = coord p by funext k; simp [mask,coord,eq_comm]]
    simpa using origin (q := q) A (coord p)
  | @insert i T hi ih =>
    obtain ⟨hpi,hout⟩ := not_or.mp (mt mem_insert.mpr hp)
    have step := rotate (Ne.symm hpi) h (ih hout)
    have eq : transv i p (mask p T) = mask p (insert i T) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [transv_apply,mask,(Ne.symm hpi),hi]
      · simp [transv_apply,mask,hk,(Ne.symm hk)]
    rw [eq] at step
    rwa [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

lemma Carry.mono {t u : V m} {c d : ℝ} (k : Carry q A t u c) (h : c ≤ d) : Carry q A t u d := by
  obtain ⟨T,π,hπ,hT,he⟩ := k
  exact ⟨T,π,hπ,hT,fun a ha v => (he a ha v).trans h⟩

theorem reach (h : Constants q A ε) (he : 0 ≤ ε) (p : Fin m) (u : V m) (hu : u ≠ 0) :
    Carry q A (coord p) u (m * ε) := by
  let T := (univ.erase p).filter (fun i => u i = 1)
  have mem (k) : k ∈ T ↔ k ≠ p ∧ u k = 1 := by simp [T]
  have hp : p ∉ T := by simp [mem]
  have hh := fill h p T hp
  have lt : T.card < m := by
    have aux := card_lt_card (ssubset_iff_of_subset (subset_univ T) |>.mpr ⟨p,mem_univ p,hp⟩)
    simpa only [card_univ,Fintype.card_fin] using aux
  have off (k) (hk : k ≠ p) : mask p T k = u k := by
    have ht : k ∈ T ↔ u k = 1 := (mem k).trans (and_iff_right hk)
    simp only [mask,ht,hk,false_or]
    exact (by decide : ∀ y : ZMod 2, (if y = 1 then 1 else 0) = y) _
  have top : mask p T p = 1 := by simp [mask]
  by_cases ht : u p = 1
  · have all : mask p T = u := by
      funext k
      by_cases hk : k = p
      · subst k; rw [top, ht]
      · exact off k hk
    rw [all] at hh
    exact hh.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lt.le) he)
  obtain ⟨j,hj⟩ : ∃ j, u j = 1 := by
    by_contra! hn
    exact hu (funext fun k => (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ (hn k))
  have hpj : p ≠ j := by rintro rfl; exact ht hj
  have all : transv p j (mask p T) = u := by
    funext k
    rw [transv_apply]
    by_cases hk : p = k
    · subst k
      rw [if_pos rfl,top, off j hpj.symm,hj]
      exact (by decide : ∀ x : ZMod 2, x ≠ 1 → 1 + 1 = x) _ ht
    · rw [if_neg hk,off k (Ne.symm hk)]
  have step := rotate hpj h hh
  rw [all] at step
  apply step.mono
  have le : (T.card:ℝ) + 1 ≤ m := by exact_mod_cast lt
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right le he

theorem coordinates (hm : 1 ≤ m) (h : Constants q A ε) (he : 0 ≤ ε) (col : G → Fin m)
    (shear : ∀ a, A a → ∀ s v, v (col s) = 0 →
      Sec5.Tables.err q.P (push (q.τ s) (a.bit v)) (a.bit v) ≤ ε) :
    ∃ C : Coordinates q m, ∀ a, A a → Moves C a (m * ε) := by
  have choosePath (s : G) (u : V m) : ∃ (T : V m ≃+ V m) (π : Equiv.Perm q.α),
      (∀ x, π x ∈ q.P ↔ x ∈ q.P) ∧
      (u ≠ 0 → ∀ v, chi (coord (col s)) v = chi u (T v)) ∧
      (u ≠ 0 → ∀ a, A a → ∀ v, Sec5.Tables.err q.P (push π (a.bit v)) (a.bit (T v)) ≤ m * ε) := by
    by_cases hu : u = 0
    · exact ⟨AddEquiv.refl _,Equiv.refl _,fun _ => Iff.rfl,fun hn => (hn hu).elim,fun hn => (hn hu).elim⟩
    obtain ⟨T,π,hπ,hT,ha⟩ := reach h he (col s) u hu
    exact ⟨T,π,hπ,fun _ => hT, fun _ => ha⟩
  choose T π keeps acts err using choosePath
  refine ⟨⟨fun s => coord (col s), T, π, keeps, acts⟩, fun a ha =>
    ⟨fun s v hv => ?_,fun s u hu v => err s u hu a ha v⟩⟩
  exact (shear a ha s v ((kernel _ _).mp hv)).trans
    (le_mul_of_one_le_left he (by exact_mod_cast hm))


theorem of_rules {C B D : Type} (R : Rules (V m) C B D (G ⊕ G))
    (J : Family m q → Family m q) (hm : 1 ≤ m) (he : 0 ≤ ε)
    (letters : ∀ i j, i ≠ j → ∃ c, R.action c = transv i j)
    (constant : ∀ x c v,
      Sec5.Tables.err q.P (push (permutations q.τ (R.constant c)) ((J x).bit v))
        ((J x).bit (R.action c v)) ≤ ε)
    (col : G → Fin m)
    (shear : ∀ x s v, v (col s) = 0 →
      Sec5.Tables.err q.P (push (q.τ s) ((J x).bit v)) ((J x).bit v) ≤ ε) :
    ∃ K : Coordinates q m, ∀ x, Moves K (J x) (m * ε) := by
  have h : Constants q (fun a => ∃ x, J x = a) ε := by
    intro i j ij
    obtain ⟨c,hc⟩ := letters i j ij
    refine ⟨permutations q.τ (R.constant c), preserves_signed q.keeps _, ?_⟩
    rintro _ ⟨x,rfl⟩ v
    rw [← hc]
    exact constant x c v
  obtain ⟨K,mv⟩ := coordinates hm h he col (by rintro a ⟨x,rfl⟩; exact shear x)
  exact ⟨K,fun x => mv _ ⟨x,rfl⟩⟩

end RankTail
