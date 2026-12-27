import Support.ImproveTables

/-!
The row decoder realizes a Boolean table. Disagreement across a kernel or
a linear change of coordinates is allowed on an exceptional set. Its cost
is charged once per label, so no exact finite action is required.
-/
noncomputable section
open Finset Sign Sec4 Sec5.Tables Sec7.BinTransport
namespace Improve
variable {V L α : Type} [Fintype V] [Fintype α] [DecidableEq α] {P : Finset α}

lemma avg_perm (g : Equiv.Perm α) (h : ∀ i, g i ∈ P ↔ i ∈ P) (f : α → ℝ) :
    avg P (fun i => f (g.symm i)) = avg P f := by
  rw [avg_eq,avg_eq]
  congr 1
  symm
  apply sum_equiv g (fun a => (h a).symm)
  intro i _
  simp

/-- Union bound with a pointwise charge valid on the agreement event. -/
lemma union (S : V → Prop) (a b : α → V → ℝ) {η : ℝ} (hn : 0 ≤ η)
    (agree : ∀ v, S v → avg P (fun i => miss (a i v) (b i v)) ≤ η)
    (f g : α → ℝ) (f1 : ∀ i, f i ≤ 1) (g0 : ∀ i, 0 ≤ g i)
    (ifok : ∀ i, (∀ v, S v → a i v = b i v) → f i ≤ g i) :
    avg P f ≤ avg P g + size V * η := by
  classical
  let h := fun i v => if S v then miss (a i v) (b i v) else 0
  have nonneg (i v) : 0 ≤ h i v := by
    unfold h
    split
    · exact Decode.miss_nonneg _ _
    · exact le_rfl
  have point (i) : f i ≤ g i + ∑ v, h i v := by
    by_cases ok : ∀ v, S v → a i v = b i v
    · exact (ifok i ok).trans (le_add_of_nonneg_right (sum_nonneg fun v _ => nonneg i v))
    push Not at ok
    obtain ⟨v,hv,hne⟩ := ok
    have eq : h i v = 1 := by simp [h,hv,miss,hne]
    have le := single_le_sum (f := h i) (fun t _ => nonneg i t) (mem_univ v)
    linarith only [le,eq,f1 i,g0 i]
  refine (monotone P point).trans ?_
  rw [avg_add]
  apply add_le_add le_rfl
  have coord (v) : avg P (fun i => h i v) ≤ η := by
    by_cases hv : S v
    · simpa only [h,if_pos hv] using agree v hv
    · simpa [h,hv,avg] using hn
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun v _ => coord v).trans ?_
  exact le_of_eq (by simp [size])

variable [AddCommGroup V] [DecidableEq V] [Fintype L] [Nonempty L] {c : L → V → ℝ}

def decode (c : L → V → ℝ) (x : Table V P) : Table V P :=
  ⟨fun v i => decide (Decode.corrected c (row x i) v = -1)⟩

omit [Nonempty L] [Fintype α] [DecidableEq α] in
lemma decoded (hc : Decode.Characters c) (x : Table V P) (i : α) :
    row (decode c x) i = Decode.corrected c (row x i) := by
  funext v
  have aux (u : ℝ) (h : u^2 = 1) : spin (decide (u = -1)) = u := by
    have hu : u = 1 ∨ u = -1 := by
      have prod : (u-1)*(u+1) = 0 := by linarith
      rcases mul_eq_zero.mp prod with h|h
      · left; linarith
      · right; linarith
    rcases hu with rfl|rfl <;> norm_num [spin]
  exact aux _ (Decode.corrected_sq c hc (row x i) v)

omit [Nonempty L] in
lemma exact_add (hc : Decode.Characters c) (x : Table V P) : eps (decode c x) = 0 := by
  simp [eps,avg,decoded hc,decoded_zero hc]

omit [Nonempty L] in
lemma exact_zero (hc : Decode.Characters c) (x : Table V P) :
    err P ((decode c x).bit 0) (fun _ => false) = 0 := by
  rw [err_eq]
  change avg P (fun i => miss (row (decode c x) i 0) _) = 0
  simp [avg,decoded hc,Decode.corrected_zero c hc,spin,miss]

def bad (x : Table V P) := avg P (fun i => Decode.bad (row x i))

theorem decode_cost (hc : Decode.Characters c) (x : Table V P) :
    rho x (decode c x) ≤ eps x + bad x := by
  simp only [rho,decoded hc]
  exact Decode.weighted_distance c (mass P) (row x) hc (mass_nn P) (signed x)

/-- A shared additive change of variables survives correction, up to the
sum of the individual input-label disagreements. -/
theorem decode_linear (hc : Decode.Characters c) (x : Table V P) (g : Equiv.Perm α)
    (σ : V ≃+ V) {η : ℝ} (hn : 0 ≤ η)
    (hag : ∀ v, err P (push g (x.bit v)) (x.bit (σ v)) ≤ η) (v : V) :
    err P (push g ((decode c x).bit v)) ((decode c x).bit (σ v)) ≤ size V * η := by
  rw [err_eq]
  change avg P (fun i => miss (row (decode c x) (g.symm i) v)
    (row (decode c x) i (σ v))) ≤ _
  simp only [decoded hc]
  let f := fun i => miss (Decode.corrected c (row x (g.symm i)) v)
    (Decode.corrected c (row x i) (σ v))
  have h₁ (i) : f i ≤ 1 := by unfold f miss; split <;> norm_num
  have h₂ : ∀ v, True → avg P (fun i => miss (row x (g.symm i) v) (row x i (σ v))) ≤ η := by
    intro w _
    have h := hag w
    rw [err_eq] at h
    exact h
  have h₃ (i) (hi : ∀ w, True → row x (g.symm i) w = row x i (σ w)) : f i ≤ 0 := by
    have h : row x (g.symm i) = fun w => row x i (σ w) := funext fun w => hi w trivial
    simp [f,h,Decode.equivariant c hc _ (signed x i) σ,miss]
  simpa only [avg,mul_zero,sum_const_zero,zero_add] using
    union (fun _ => True) (fun i => row x (g.symm i)) (fun i w => row x i (σ w))
      hn h₂ f (fun _ => 0) h₁ (fun _ => le_rfl) h₃

/-- Disagreement of the decoded stabilizer bit is charged to the bad
endpoints plus an error for failure of input agreement on its hyperplane. -/
theorem decode_stab (hc : Decode.Characters c) (x : Table V P) (g : Equiv.Perm α)
    (hp : ∀ i, g i ∈ P ↔ i ∈ P) (t : L) (z : V) (hz : c t z = 1) {η : ℝ} (hn : 0 ≤ η)
    (hag : ∀ v, c t v = 1 → err P (push g (x.bit v)) (x.bit v) ≤ η) :
    err P (push g ((decode c x).bit z)) ((decode c x).bit z) ≤ 2*bad x + size V * η := by
  rw [err_eq]
  change avg P (fun i => miss (row (decode c x) (g.symm i) z)
    (row (decode c x) i z)) ≤ _
  simp only [decoded hc]
  let f := fun i => miss (Decode.corrected c (row x (g.symm i)) z)
    (Decode.corrected c (row x i) z)
  have h₁ (i) : f i ≤ 1 := by unfold f miss; split <;> norm_num
  have h₂ : ∀ v, c t v = 1 → avg P (fun i => miss (row x (g.symm i) v) (row x i v)) ≤ η := by
    intro v hv
    have h := hag v hv
    rw [err_eq] at h
    exact h
  let b := fun i => Decode.bad (row x i)
  have h := union (fun v => c t v = 1) (fun i => row x (g.symm i)) (row x)
    hn h₂ f (fun i => b (g.symm i) + b i) h₁
    (fun _ => add_nonneg (Decode.bad_nonneg _) (Decode.bad_nonneg _))
    (fun i hi => Decode.motion c hc _ _ (signed x _) (signed x i) t hi z hz)
  rw [avg_add,avg_perm g hp b,← two_mul] at h
  exact h

end Improve
