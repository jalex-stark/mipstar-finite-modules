import FiniteModules.Rational

/-! Strict unnormalized spectral gaps to certificates on signed lists, also
for a subgroup followed by its inclusion in the ambient group. -/
noncomputable section
namespace FiniteModules.OzawaStep
open Published Squares Finset Sec7
variable {G J I : Type} [Group G] {b : ℝ}

lemma bound_gap {s : Finset G} (hb : 0 < b) (h : inverseBound (s : Set G) b) :
    gap s (2*b^2)⁻¹ := by
  intro E _ _ _ ρ hρ x hx
  let e := fun g => ‖ρ g x - x‖ ^ 2
  let c := ∑ g ∈ s, e g
  have nn (g) : 0 ≤ e g := sq_nonneg _
  have hc : 0 ≤ c := sum_nonneg fun g _ => nn g
  have hle (g) (hg : g ∈ s) : ‖ρ g x - x‖ ≤ Real.sqrt c :=
    Real.le_sqrt_of_sq_le (single_le_sum (f := e) (fun t _ => nn t) hg)
  have h' := h E ρ hρ x hx _ (Real.sqrt_nonneg c) hle
  have hs := pow_le_pow_left₀ (norm_nonneg x) h' 2
  rw [mul_pow,Real.sq_sqrt hc] at hs
  rw [show 2 * (2 * b^2)⁻¹ = (b^2)⁻¹ by field_simp,
    inv_mul_le_iff₀ (by positivity)]
  exact hs

theorem raw [Fintype J] (oz : Published.Ozawa) (f : J → G) (inj : Function.Injective f)
    (symm : ∀ j, (f j)⁻¹ = f j) (gen : Subgroup.closure (Set.range f) = ⊤)
    (hb : 0 < b) (h : inverseBound (Set.range f) b) :
    let d := ∑ j, (1 - atom (f j))
    Squares (d*d - (8*b^2)⁻¹ • d) := by
  classical
  let s := univ.image f
  have hs : (s : Set G) = Set.range f := by simp [s]
  have hi (g : G) (hg : g ∈ s) : g⁻¹ ∈ s := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    rw [symm]
    exact mem_image_of_mem _ (mem_univ _)
  have hd : (8*b^2)⁻¹ < (2*b^2)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [sq_pos_of_pos hb])
  have hz := real_gap oz s hi (by rw [hs,gen])
    (bound_gap hb (by rw [hs]; exact h)) (by positivity) hd
  have he : laplacian s = ∑ j, (1 - atom (f j)) :=
    sum_image (f := fun g => 1 - atom g) inj.injOn
  rw [he] at hz
  exact hz

theorem identity [Fintype J] (oz : Published.Ozawa) (f : J → G) (inj : Function.Injective f)
    (symm : ∀ j, (f j)⁻¹ = f j) (gen : Subgroup.closure (Set.range f) = ⊤)
    (hb : 0 < b) (h : inverseBound (Set.range f) b)
    {R : Set (FreeGroup I)} (φ : G →* PresentedGroup R) (g : J ⊕ J → FreeGroup I)
    (pos : ∀ j, PresentedGroup.mk R (g (.inl j)) = φ (f j))
    (neg : ∀ j, PresentedGroup.mk R (g (.inr j)) = φ (f j)) :
    Identity R g (8 * (Fintype.card (J ⊕ J) : ℝ) * b^2)⁻¹ := by
  have hc := (raw oz f inj symm gen hb h).map φ
  simp only [map_sub,map_mul,map_smul,map_sum,map_one,push_atom] at hc
  have ha := hc.rescale (Fintype.card (J ⊕ J) : ℝ)⁻¹
  have equal : (Fintype.card (J ⊕ J) : ℝ)⁻¹ * (8*b^2)⁻¹ =
      (8 * (Fintype.card (J ⊕ J) : ℝ) * b^2)⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  rw [equal] at ha
  change Squares (Certificate.push R (Certificate.lazyD g) * Certificate.push R (Certificate.lazyD g)
    - (8 * (Fintype.card (J ⊕ J) : ℝ) * b^2)⁻¹ • Certificate.push R (Certificate.lazyD g))
  rw [signed_laplacian g (fun j => φ (f j)) pos neg]
  exact ha

end FiniteModules.OzawaStep
