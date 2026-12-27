import FiniteModules.Squares

/-! Normalize a symmetric set by its actual cardinality. Apply the
rational clause of Ozawa at an intermediate threshold, then absorb the
difference as a nonnegative multiple of the Laplacian. -/
noncomputable section
namespace FiniteModules.OzawaStep
open Published Squares Finset
open scoped Classical
variable {G : Type} [Group G]

theorem lap_squares (s : Finset G) (symm : ∀ g ∈ s, g⁻¹ ∈ s) :
    Squares (laplacian s) := by
  have inv : ∑ g ∈ s, (1 - atom g⁻¹) = ∑ g ∈ s, (1 - atom g) :=
    Finset.sum_bij' (fun g _ => g⁻¹) (fun g _ => g⁻¹) symm symm
      (fun g _ => inv_inv g) (fun g _ => inv_inv g) (fun _ _ => rfl)
  have twice : Squares (laplacian s + laplacian s) := by
    have h : Squares (∑ g ∈ s, dag (1 - atom g) * (1 - atom g)) :=
      Squares.sum s fun _ _ => Squares.single _
    convert h using 1
    calc
      _ = ∑ g ∈ s, ((1-atom g)+(1-atom g⁻¹)) := by
        rw [Finset.sum_add_distrib,inv]
        rfl
      _ = _ := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_sub,dag_one,dag_atom,sub_mul,one_mul,mul_sub,mul_one,atom_mul,
          inv_mul_cancel,atom_one]
        abel
  have h := twice.smul (show 0 ≤ (1:ℝ)/2 by norm_num)
  rwa [smul_add,← add_smul,show (1:ℝ)/2+1/2 = 1 by norm_num,one_smul] at h

def mass (s : Finset G) (g : G) : ℚ := if g ∈ s then (s.card:ℚ)⁻¹ else 0

omit [Group G] in
lemma value (s : Finset G) {g : G} (hg : g ∈ s) :
    (mass s g : ℝ) = (s.card:ℝ)⁻¹ := by simp [mass,hg]

lemma normalized (s : Finset G) :
    delta s (mass s) = (s.card:ℝ)⁻¹ • laplacian s := by
  rw [delta,laplacian,Finset.smul_sum]
  exact sum_congr rfl fun g hg => by rw [value s hg]

lemma normalize_gap (s : Finset G) {δ : ℝ} (h : gap s δ) :
    measuredGap s (mass s) (δ / s.card) := by
  intro E _ _ _ ρ hρ x hx
  calc
    _ = (s.card:ℝ)⁻¹ * (2 * δ * ‖x‖^2) := by ring
    _ ≤ (s.card:ℝ)⁻¹ * ∑ g ∈ s, ‖ρ g x - x‖^2 :=
      mul_le_mul_of_nonneg_left (h E ρ hρ x hx) (by positivity)
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun g hg => by rw [value s hg]

theorem uniform (oz : Published.Ozawa) (s : Finset G) (symm : ∀ g ∈ s, g⁻¹ ∈ s)
    (gen : Subgroup.closure (s : Set G) = ⊤) (ne : s.Nonempty)
    {δ : ℝ} (h : gap s δ) {q : ℚ} (hq : 0 < q) (hlt : (q:ℝ) < δ / s.card) :
    Squares (delta s (mass s) * delta s (mass s) - (q : ℝ) • delta s (mass s)) := by
  have hc : (s.card:ℚ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr ne)).ne'
  have pos (g : G) (hg : g ∈ s) : 0 < mass s g := by
    rw [mass,if_pos hg]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ne))
  have total : ∑ g ∈ s, mass s g = 1 := by
    calc
      _ = ∑ _g ∈ s, (s.card:ℚ)⁻¹ := sum_congr rfl fun _ hg => if_pos hg
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc]
  obtain ⟨r,c,z,hc',e⟩ := oz G s (mass s) pos (fun _ hg => if_neg hg)
    (fun g hg => ⟨symm g hg,by simp [mass,hg,symm g hg]⟩) total gen q hq _
    hlt (normalize_gap s h)
  rw [e]
  apply Squares.sum
  intro j _
  exact (Squares.single (rationalImage (z j))).smul (by exact_mod_cast (hc' j).le)

theorem real_gap (oz : Published.Ozawa) (s : Finset G) (symm : ∀ g ∈ s, g⁻¹ ∈ s)
    (gen : Subgroup.closure (s : Set G) = ⊤)
    {δ κ : ℝ} (h : gap s δ) (hk : 0 < κ) (lt : κ < δ) :
    Squares (laplacian s * laplacian s - κ • laplacian s) := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp [laplacian,Squares.zero]
  have hc : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_lt_div_of_pos_right lt hc)
  have hp : 0 < q := by exact_mod_cast (div_pos hk hc).trans hq
  have hs := (uniform oz s symm gen ne h hp hq').rescale (s.card:ℝ)
  rw [normalized,smul_smul,mul_inv_cancel₀ hc.ne',one_smul] at hs
  have diff : 0 ≤ (s.card:ℝ) * (q:ℝ) - κ :=
    sub_nonneg.mpr ((div_lt_iff₀' hc).mp hq).le
  convert hs.add ((lap_squares s symm).smul diff) using 1
  rw [sub_smul]
  abel

end FiniteModules.OzawaStep
