import FiniteModules.ReadTests

/-! Zero Pass gives every equality with zero loss. A common bound on
the individual equalities gives Pass after taking one square root and
summing over the fixed signed auxiliary alphabet. -/
noncomputable section
namespace FiniteModules.Checks
open Sec7 Sec7.TestBridge Sec4.Characters Improve.Bit.Canonical
variable {m : ℕ} {S H N : Type} [Fintype S] [Fintype H] [Fintype N] [DecidableEq N]
    (T : Trial m S H N) (D : Layout m S H) (w : List S)

theorem solution (h : T.Pass D w 0) : Packet.Satisfies (file D w) (assignment T) 0 := by
  obtain ⟨hu,ha,hn,hl,hz,ht,hj⟩ := h
  refine ⟨assigned T hu,(local_iff D (fun x => Packet.error (assignment T) x ≤ 0) w).mpr ?_⟩
  refine ⟨?_,fun i => ?_,?_,fun i => ?_,?_⟩
  · rw [read_anti T D w hu]
    exact hj
  · rw [read_aux T D hu]
    simpa only [sq,zero_mul] using ha i
  · rintro ⟨s,i⟩
    rw [read_norm T D hu]
    exact hn s i
  · rw [read_amb]
    exact hl i
  · intro v hv
    let p : Pos w := ⟨v,hv⟩
    refine ⟨?_,fun i => ?_,fun a => ?_,fun a => ?_,fun a => ?_,?_⟩
    · rintro ⟨i,a⟩
      rw [read_commute T D w hu p]
      exact (Finset.single_le_sum (f:=fun t =>
        (matrixTrace N).Q (bracket (T.Z D w (p,i)) (T.U t)))
        (fun _ _ => (matrixTrace N).nn _) (Finset.mem_univ a)).trans (hz (p,i)).1
    · rw [read_square T D w hu p]
      exact (hz (p,i)).2
    · rw [read_add T D w hu p]
      exact ht (.inl a) p
    · rw [read_constant T D w hu p]
      exact ht (.inr (.inl a)) p
    · rw [read_stab T D w hu p]
      exact ht (.inr (.inr (.inl a))) p
    · cases v with
      | nil => simp [adjacentRules,OK]
      | cons s v =>
        rw [adjacentRules,batch_iff]
        intro i
        let a : Occ w (s,i) := ⟨⟨v,(List.suffix_cons s v).trans hv⟩,hv⟩
        rw [read_row T D w hu (s,i) a]
        exact ht (.inr (.inr (.inr (s,i)))) a

def envelope (H : Type) [Fintype H] (δ : ℝ) :=
  Real.sqrt δ + δ + (Fintype.card (H ⊕ H) : ℝ) * δ

theorem sound (hu : T.Unitary) {δ : ℝ} (hd : 0 ≤ δ)
    (h : Packet.Satisfies (file D w) (assignment T) δ) : T.Pass D w (envelope H δ) := by
  let R := fun x => Packet.error (assignment T) x ≤ δ
  obtain ⟨hj,ha,hn,hl,hv⟩ := (local_iff D R w).mp h.2
  have non := Real.sqrt_nonneg δ
  have pos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (H ⊕ H))) hd
  have le : δ ≤ envelope H δ := by unfold envelope; linarith only [non,pos]
  have root : Real.sqrt δ ≤ envelope H δ := by unfold envelope; linarith only [hd,pos]
  refine ⟨hu,fun i => ?_,fun s i => ?_,fun i => ?_,?_,?_,?_⟩
  · rw [← read_aux T D hu]
    exact (show Packet.error _ _ ≤ δ from ha i).trans ((Real.sqrt_le_iff).mp root).2
  · dsimp only
    rw [← read_norm T D hu]
    exact (show Packet.error _ _ ≤ δ from hn (s,i)).trans le
  · rw [← read_amb]
    exact (show Packet.error _ _ ≤ δ from hl i).trans le
  · rintro ⟨p,i⟩
    obtain ⟨hc,hs,_⟩ := hv p.val p.property
    constructor
    · calc
        _ ≤ ∑ _ : H ⊕ H, δ := by
          apply Finset.sum_le_sum
          intro a _
          rw [← read_commute T D w hu p i a]
          exact hc (i,a)
        _ = (Fintype.card (H ⊕ H) : ℝ) * δ := by simp [nsmul_eq_mul]
        _ ≤ _ := le_add_of_nonneg_left (add_nonneg non hd)
    · rw [← read_square T D w hu p i]
      exact (show Packet.error _ _ ≤ δ from hs i).trans le
  · intro j p
    change tupleError T D w j p ≤ _
    apply le_trans _ le
    rcases j with a|a|a|d
    · change Pos w at p
      rw [← read_add T D w hu p a]
      exact (hv p.val p.property).2.2.1 a
    · change Pos w at p
      rw [← read_constant T D w hu p a]
      exact (hv p.val p.property).2.2.2.1 a
    · change Pos w at p
      rw [← read_stab T D w hu p a]
      exact (hv p.val p.property).2.2.2.2.1 a
    · change Occ w d at p
      rw [← read_row T D w hu d p]
      have r := (hv _ p.property).2.2.2.2.2
      rw [adjacentRules,batch_iff] at r
      exact r d.2
  · exact (read_anti T D w hu).symm.trans_le ((show Packet.error _ _ ≤ δ from hj).trans le)

end FiniteModules.Checks
