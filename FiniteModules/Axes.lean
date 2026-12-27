import FiniteModules.PairSOS

/-! Sum the ordered pairs with the diagonal removed, then compute the
pushed lazy Laplacian for all signed letters, including all zero labels. -/
noncomputable section
namespace FiniteModules.Heis
open Finset Sec7

variable {I G F : Type} [Group G] [Fintype I] {c : ℝ}

theorem sum_pairs (s : I → GA G) (hs : ∀ i, Proj (s i))
    (hp : ∀ i j, Squares (energy c (s i + s j)))
    (hc : 0 ≤ (1/2:ℝ) - ((Fintype.card I : ℝ)-1)*c) :
    let t := ∑ i, s i
    Squares (t*t - (1/2:ℝ) • t) := by
  classical
  let cost := fun i j => s i*s j + s j*s i + c • s i + c • s j -
    (if i = j then (2+2*c) • s i else 0)
  have pos (i j) : Squares (cost i j) := by
    unfold cost
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,(hs i).idem,show s i+s i+c • s i+c • s i = (2+2*c) • s i by module,
        sub_self]
      exact Squares.zero
    · rw [if_neg h,sub_zero]
      convert hp i j using 1
      rw [energy,mul_add,add_mul,add_mul,(hs i).idem,(hs j).idem]
      module
  let t := ∑ i, s i
  have row (i) : ∑ j, cost i j =
      s i*t + t*s i + (Fintype.card I : ℝ) • (c • s i) + c • t - (2+2*c) • s i := by
    simp only [cost,t,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,← smul_sum,
      sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,sum_ite_eq,mem_univ,if_true]
    rw [smul_comm c (Fintype.card I : ℝ)]
  have total : ∑ i, ∑ j, cost i j =
      t*t + t*t + (Fintype.card I : ℝ) • (c • t) + (Fintype.card I : ℝ) • (c • t)
        - (2+2*c) • t := by
    simp only [row,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,← smul_sum,
      sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,t]
    rw [smul_comm c (Fintype.card I : ℝ)]
  have hp' : Squares (∑ i, ∑ j, cost i j) :=
    Squares.sum _ fun i _ => Squares.sum _ fun j _ => pos i j
  have ht : Squares t := Squares.sum _ fun i _ => (hs i).squares
  rw [total] at hp'
  convert (hp'.smul (show 0 ≤ (1/2:ℝ) by norm_num)).add (ht.smul hc) using 1
  change t*t - (1/2:ℝ) • t = _
  module

variable [Field F] [Fintype F]

omit [Field F] in
lemma avg_sum [Nonempty F] (u : I × F → G) :
    (Fintype.card ((I × F) ⊕ (I × F)) : ℝ)⁻¹ • ∑ j, (1 - atom (u j)) =
    (2 * (Fintype.card I : ℝ))⁻¹ • ∑ i, (1 - avg (axis u i)) := by
  have h (i : I) : ∑ a, (1 - atom (u (i,a))) =
      (Fintype.card F : ℝ) • (1-avg (axis u i)) := by
    rw [sum_sub_distrib,sum_const,card_univ,smul_sub,avg,smul_smul,
      mul_inv_cancel₀ (by positivity),one_smul,Nat.cast_smul_eq_nsmul]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [h,← smul_sum,Fintype.card_sum,Fintype.card_prod,Nat.cast_ofNat,Nat.cast_mul,
    ← two_mul]
  rw [← mul_assoc,mul_inv_rev,smul_smul,mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]

theorem full (u : I × F → G) (hu : Laws u)
    (two : ∀ a : F, a+a = 0)
    (large : 2 * (Fintype.card I : ℝ) < Real.sqrt (Fintype.card F : ℝ)) :
    let d := (2 * (Fintype.card I : ℝ))⁻¹ • ∑ i, (1 - avg (axis u i))
    Squares (d*d - (1/(4 * (Fintype.card I : ℝ))) • d) := by
  let c := (Real.sqrt (Fintype.card F : ℝ))⁻¹
  have hc : 0 < c := by unfold c; positivity
  by_cases hi : Fintype.card I = 0
  · simp only [hi,Nat.cast_zero,mul_zero,inv_zero,zero_smul,smul_zero,sub_zero]
    exact Squares.zero
  have hI : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have hc' : c < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hI,large])
  have hc₂ : (Fintype.card F : ℝ)⁻¹ = c*c := by
    unfold c
    rw [← mul_inv,Real.mul_self_sqrt (by positivity)]
  have hr : 0 ≤ (1/2:ℝ) - ((Fintype.card I : ℝ)-1)*c := by
    unfold c
    rw [sub_nonneg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [large]
  have hs := sum_pairs (fun i => 1-avg (axis u i)) (fun i => (hu.1 i).proj.compl)
    (fun i j => (hu.2 i j).bound (hu.1 i) (hu.1 j) two hc hc' hc₂) hr
  have he := hs.rescale (2*(Fintype.card I : ℝ))⁻¹
  rw [show (2*(Fintype.card I : ℝ))⁻¹ * (1/2) = 1/(4*Fintype.card I) by
    have : (Fintype.card I : ℝ) ≠ 0 := by linarith only [hI]
    field_simp; ring] at he
  exact he

theorem certificate {l : ℕ} {rel : Fin l → List ((I × F) ⊕ (I × F))}
    (hu : Laws (PresentedGroup.of (rels := Prepared.presentation rel)))
    (two : ∀ a : F, a+a = 0)
    (large : 2 * (Fintype.card I : ℝ) < Real.sqrt (Fintype.card F : ℝ)) :
    Identity (Prepared.presentation rel) (Decompose.signed (I × F))
      (1/(4 * (Fintype.card I : ℝ))) := by
  let R := Prepared.presentation rel
  let u := PresentedGroup.of (rels := R)
  let g := Decompose.signed (I × F)
  have pos (j) : PresentedGroup.mk R (g (.inl j)) = u j := rfl
  have neg (j) : PresentedGroup.mk R (g (.inr j)) = u j := by
    obtain ⟨i,a⟩ := j
    change PresentedGroup.mk R ((FreeGroup.of (i,a))⁻¹) = _
    rw [map_inv]
    change (axis u i a)⁻¹ = axis u i a
    rw [← (hu.1 i).neg,neg_eq_of_add_eq_zero_left (two a)]
  let d := Certificate.push R (Certificate.lazyD g)
  change Squares (d*d - (1/(4 * (Fintype.card I : ℝ))) • d)
  unfold d
  rw [signed_laplacian g u pos neg,avg_sum]
  exact full u hu two large

end FiniteModules.Heis
