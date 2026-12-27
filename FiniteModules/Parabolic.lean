import FiniteModules.Subgroups
import FiniteModules.Kazhdan

/-! Explicit inverse Kazhdan bound for the subgroup with one forbidden column. -/
noncomputable section
namespace FiniteModules.Lower
open Published Sec5.Linearize Improve.Bit.Canonical Displacement Finset
variable {G S O E : Type} [Group G] {m : ℕ} {eqs : O → List S × Option (List S)}
    (L : Improve.Bit.System m (Presented eqs) G) (b : Fin m)

lemma commute {i : Fin m} {j k : J b} (ij : i ≠ j.val) (ki : k.val ≠ i) (r s) :
    row L b k r * x L b i j s = x L b i j s * row L b k r := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul,val L b ij,row_val]
  exact L.disjoint k.property.symm ij j.property.symm ki _ _

lemma normalized (i : Fin m) (j : J b) (ij : i ≠ j.val) (s) :
    ∀ g ∈ rows L b univ, (x L b i j s)⁻¹ * g * x L b i j s ∈ rows L b univ := by
  let a := x L b i j s
  let T := rows L b univ
  suffices T ≤ T.comap (MulAut.conj a⁻¹).toMonoidHom by
    intro g hg
    have h : a⁻¹ * g * (a⁻¹)⁻¹ ∈ T := this hg
    rwa [inv_inv] at h
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨k,_,r,rfl⟩
  change (x L b i j s)⁻¹ * row L b k r * ((x L b i j s)⁻¹)⁻¹ ∈ T
  rw [inv_inv,mul_assoc]
  by_cases ki : k.val = i
  · subst i
    rw [row_chain L b k j ij,← mul_assoc (row L b j _),commute L b ij ij.symm,mul_assoc (x L b _ _ s),
      inv_mul_cancel_left]
    exact T.mul_mem (row_mem L b _ (mem_univ _) _) (row_mem L b _ (mem_univ _) _)
  · rw [commute L b ij ki,inv_mul_cancel_left]
    exact row_mem L b k (mem_univ _) _

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : P L b →* Module.End ℝ E}

lemma row_bound (hρ : orthogonal ρ) (y : E) (d : ℝ)
    (h : ∀ j r, ‖ρ (row L b j r) y - y‖ ≤ d) (s : Finset (J b)) :
    ∀ g ∈ rows L b s, ‖ρ g y - y‖ ≤ s.card * d := by
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    simp [row_empty L b g hg]
  | @insert j s hj ih =>
    intro g hg
    obtain ⟨r,u,hu,rfl⟩ := Lower.split L b s j g hg
    apply (Displacement.mul hρ _ _ y).trans
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ d]
    exact add_le_add (h j r) (ih u hu)

lemma fixed_of_generators {A : Type} {π : G →* Module.End ℝ E} (s : A → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) {y : E} (h : ∀ i, π (s i) y = y) :
    ∀ g, π g y = y := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range s) := by rw [hs]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ hm => obtain ⟨i,rfl⟩ := hm; exact h i
  | one => rw [map_one,Module.End.one_apply]
  | mul g u _ _ hg hu => rw [map_mul,Module.End.mul_apply,hu,hg]
  | inv g _ hg =>
    calc
      π g⁻¹ y = π g⁻¹ (π g y) := by rw [hg]
      _ = y := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

variable [Fintype S]

theorem estimate (ej : EJPropertyT) (hl : Long eqs) (hm : 5 ≤ m) :
    inverseBound (Set.range (name L b)) (Parameters.D (Fintype.card S) m) := by
  intro F _ _ _ π ho v hv ε he hd
  let c := B (Fintype.card S) (m-1)
  have hletter (i : Fin m) (j : J b) (ij : i ≠ j.val) (s) :
      ‖π (x L b i j (coeff eqs s)) v - v‖ ≤ ε := by
    rw [unit L b i j ij s]
    exact hd _ (Set.mem_range_self _)
  obtain ⟨y,fix,le⟩ := Displacement.block ej hl (lower L b hm) ho v ε he
    (fun _ _ ij s => hletter _ _ (apart b ij) s)
  have lower_fix (i j : J b) (ij : i.val ≠ j.val) (r) : π (x L b i.val j r) y = y := by
    obtain ⟨k,rfl⟩ := (number b).surjective i
    obtain ⟨l,rfl⟩ := (number b).surjective j
    exact fix k l (by rintro rfl; contradiction) r
  have rows_le (j : J b) (r) : ‖π (row L b j r) y - y‖ ≤ 2 * ((1 + 2*c) * ε) := by
    obtain ⟨t,ht,hj,_⟩ := Roots.spare L.rank b j.val b
    let i : J b := ⟨t,ht⟩
    have hc := Displacement.comm ho (row L b i 1) (x L b i.val j r) y (lower_fix i j hj r)
    rw [row_chain L b i j hj,one_mul,mul_inv_cancel_right] at hc
    have h₀ : ‖π (row L b i 1) v - v‖ ≤ ε := hletter _ _ ht.symm none
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (shift ho _ v y).trans
    change ‖v-y‖ ≤ c * ε at le
    linarith only [le,h₀]
  have hrow := row_bound L b ho y _ rows_le univ
  rw [card_univ,show Fintype.card (J b) = m-1 from Parameters.without b] at hrow
  obtain ⟨z,hz,hzrow,hzlo⟩ := orbit ho _ _ _ hrow
  have fixall : ∀ g, π g z = z := by
    apply fixed_of_generators _ (generation L b)
    rintro ⟨⟨⟨⟨i,j⟩,ij⟩,s⟩,jb⟩
    let k : J b := ⟨j,jb⟩
    change π (name L b ⟨(off ij,s),jb⟩) z = z
    rw [← unit L b i k ij s]
    by_cases ib : i = b
    · subst i
      exact hzrow _ (row_mem L b k (mem_univ _) _)
    · exact hzlo _ (lower_fix ⟨i,ib⟩ k ij _) (normalized L b _ _ ij _)
  apply (off_bound hv fixall).trans
  apply (norm_sub_le_norm_sub_add_norm_sub v y z).trans
  exact (add_le_add le hz).trans_eq (by unfold Parameters.D c; ring)

end FiniteModules.Lower
