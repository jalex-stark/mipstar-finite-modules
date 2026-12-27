import Support.TailSampler

/-! Nonzero directions, generator edges and a Young inequality for variation. -/
noncomputable section
open Finset Sec4.Characters
namespace RankTail
variable {m : ℕ} {X : Type} {P : Finset X} {F : X → Pair m → ℝ} {d : ℝ}

theorem directional (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hf : ∀ x ∈ P, ∀ a, 0 ≤ F x a ∧ F x a ≤ 1) {t : V m}
    (h : ∀ u, u ≠ 0 → Travels P F d t u) :
    N m * err P F t ≤ 18 * mass P F + 32 * N m * d := by
  have av : ∑ u, err P F u ≤ 9 * mass P F := by
    unfold err mass
    rw [sum_comm, mul_sum]
    exact sum_le_sum (fun x hx => sample (hf x hx))
  have hij (u : V m) :
      err P F t ≤ err P F u + 16*d + (if u = 0 then err P F t else 0) := by
    by_cases hu : u = 0
    · rw [if_pos hu]
      apply le_add_of_nonneg_left
      exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    · rw [if_neg hu, add_zero]
      exact transport hf (h u hu)
  have sum := sum_le_sum (s := univ) (fun u _ => hij u)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_univ, sum_ite_eq', if_pos (mem_univ _)] at sum
  change N m * err P F t ≤ ∑ u, err P F u + N m * (16*d) + err P F t at sum
  have nb : (2:ℝ) ≤ N m := by
    unfold N Sign.size
    exact_mod_cast two_le hm
  have ep : 0 ≤ err P F t := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [sum, av, mul_le_mul_of_nonneg_right nb ep]

theorem displacement (hf : ∀ x ∈ P, ∀ a, 0 ≤ F x a ∧ F x a ≤ 1)
    {σ : Equiv.Perm X} (hσ : ∀ x, σ x ∈ P ↔ x ∈ P)
    {t : V m} (h : Fixed P F d σ t) :
    (∑ x ∈ P, (mean (F x) - mean (F (σ x)))^2) ≤ 4 * err P F t + d := by
  let e (x : X) := (slice t (F x) - mean (F x))^2
  have hp : (∑ x ∈ P, e (σ x)) = ∑ x ∈ P, e x := perm_sum σ hσ e
  calc
    _ ≤ (∑ x ∈ P, 2 * (e x + e (σ x))) + 1 * d := by
      refine exceptional h zero_le_one ?_ ?_
      · intro x _ hx
        have he := restricted hx
        unfold e
        rw [he]
        nlinarith only [sq_nonneg (2 * slice t (F (σ x)) - mean (F x) - mean (F (σ x)))]
      · intro x hx
        have he : 0 ≤ e x + e (σ x) := add_nonneg (sq_nonneg _) (sq_nonneg _)
        obtain ⟨l,r⟩ := unit_mean (hf x hx)
        obtain ⟨l',r'⟩ := unit_mean (hf (σ x) ((hσ x).mpr hx))
        nlinarith only [he,show -1 ≤ mean (F x) - mean (F (σ x)) by linarith,
          show mean (F x) - mean (F (σ x)) ≤ 1 by linarith]
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, hp]
      change 2 * (err P F t + err P F t) + 1*d = _
      ring

private lemma young {u v B : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    B * |u^2-v^2| ≤ (u-v)^2 + (B^2/2)*(u+v) := by
  have hu2 : u^2 ≤ u := by nlinarith [hu.1,hu.2]
  have hv2 : v^2 ≤ v := by nlinarith [hv.1,hv.2]
  have aux : (u+v)^2 ≤ 2*(u+v) := by nlinarith only [hu2,hv2,sq_nonneg (u-v)]
  have hj := mul_le_mul_of_nonneg_left aux (sq_nonneg B)
  rcases le_total (u^2) (v^2) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hj,sq_nonneg (2*(v-u) - B*(u+v))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hj,sq_nonneg (2*(u-v) - B*(u+v))]

theorem edge (hm : 1 ≤ m) (hd : 0 ≤ d) {B : ℝ} (hb : 0 < B) (hb' : 72 ≤ N m * B^2)
    (hf : ∀ x ∈ P, ∀ a, 0 ≤ F x a ∧ F x a ≤ 1)
    {σ : Equiv.Perm X} (hσ : ∀ x, σ x ∈ P ↔ x ∈ P)
    {t : V m} (h : Fixed P F d σ t) (ht : ∀ u, u ≠ 0 → Travels P F d t u) :
    (∑ x ∈ P, |mean (F x)^2 - mean (F (σ x))^2|) ≤ 2*B*mass P F + 129*d/B := by
  have hm0 : 0 ≤ mass P F := sum_nonneg fun x hx => (unit_mean (hf x hx)).1
  have D : 4 * err P F t ≤ B^2 * mass P F + 128*d := by
    apply le_of_mul_le_mul_left _ (pos m)
    linarith only [directional hm hd hf ht, mul_le_mul_of_nonneg_right hb' hm0]
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add B, mul_div_cancel₀ _ hb.ne', mul_sum]
  refine (sum_le_sum (s := P) (fun x hx => young (B := B) (unit_mean (hf x hx))
    (unit_mean (hf (σ x) ((hσ x).mpr hx))))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, perm_sum σ hσ (fun x => mean (F x))]
  have hh := displacement hf hσ h
  unfold mass at *
  linarith only [D, hh]

end RankTail
