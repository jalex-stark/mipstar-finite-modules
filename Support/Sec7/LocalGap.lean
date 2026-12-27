import Support.Sec7.PermEnergy

/-!
# A quotient certificate gives a partition of a finite permutation model

We allow an arbitrary action of the free group. Only its defining relators
have a bound on their moved sets. The residual vanishes exactly on vectors
supported away from the bad vertices. A finite neighborhood protects the
entire interval of smoothing. All cuts use the original directed arcs.
-/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Sec7.LocalGap
open Certificate Peel

variable {S A I J : Type*} [Fintype A] [DecidableEq A]
variable (π : FreeGroup S →* Equiv.Perm A)
local notation "V" => EuclideanSpace ℝ A

omit [DecidableEq A] in
/-- Equality on the support suffices to transport a vector identically. -/
theorem act_eq {g h : FreeGroup S} {x : V}
    (hx : ∀ a, π g a ≠ π h a → x a = 0) : act π g x = act π h x := by
  ext b
  rw [act_apply, act_apply]
  by_cases hb : (π g).symm b = (π h).symm b
  · rw [hb]
  have hg : π g ((π g).symm b) ≠ π h ((π g).symm b) := by
    intro e
    apply hb
    apply (π h).injective
    rw [← e, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hh : π g ((π h).symm b) ≠ π h ((π h).symm b) := by
    intro e
    apply hb
    apply (π g).injective
    rw [e, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hx _ hg, hx _ hh]

variable {R : Set (FreeGroup S)}

/-- Group the coefficients by quotient word. The only local condition is
that the input vector is zero on the selected bad vertices. -/
theorem residual_zero (f : MonoidAlgebra ℝ (FreeGroup S))
    (hf : MonoidAlgebra.mapDomain (PresentedGroup.mk R) f = 0)
    (x : V) (hx : ∀ a ∈ bad π R f, x a = 0) : ev (act π) f x = 0 := by
  let L := fun v : PresentedGroup R => fun c : ℝ => c • act π (rep R v) x
  have he := Finsupp.sum_mapDomain_index (s := f) (f := PresentedGroup.mk R)
    (h := L) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  change Finsupp.mapDomain (PresentedGroup.mk R) f = 0 at hf
  rw [hf, Finsupp.sum_zero_index] at he
  refine Eq.trans ?_ he.symm
  rw [ev_apply, Finsupp.sum]
  apply sum_congr rfl
  intro g hg
  dsimp only [L]
  congr 1
  apply act_eq
  intro a ha
  exact hx a (mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)

variable [Fintype I] (u : I → FreeGroup S)

def heat (T : Finset A) : ℕ → V
  | 0 => indicator T
  | i+1 => heat T i - ev (act π) (lazyD u) (heat T i)

theorem heat_step (T : Finset A) (i : ℕ) :
    dist (heat π u T (i+1)) (heat π u T i) =
      ‖ev (act π) (lazyD u) (heat π u T i)‖ := by
  rw [dist_comm, dist_eq_norm, heat, sub_sub_cancel]

theorem step_zero (B : Finset A) (x : V)
    (hx : ∀ a ∈ enlarge π u B, x a = 0) (a : A) (ha : a ∈ B) :
    (x - ev (act π) (lazyD u) x) a = 0 := by
  have hx0 := hx a (mem_union_left _ ha)
  have hterm (i : I) : (x - act π (u i) x) a = 0 := by
    rw [PiLp.sub_apply, act_apply, hx0]
    have hmem : (π (u i)).symm a ∈ enlarge π u B :=
      mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ ha⟩)
    rw [hx _ hmem, sub_zero]
  have hsum : (∑ i, (x - act π (u i) x)) a = 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact sum_eq_zero fun i _ => hterm i
  rw [ev_lazy, PiLp.sub_apply, PiLp.smul_apply, hx0, hsum, smul_zero, sub_zero]

/-- At time i, the vector still vanishes on the remaining k layers. -/
theorem heat_zero (B T : Finset A) (K : ℕ) (hT : T ⊆ univ \ hood π u B K)
    (i k : ℕ) (h : i + k ≤ K) (a : A) (ha : a ∈ hood π u B k) :
    heat π u T i a = 0 := by
  induction i generalizing k a with
  | zero =>
    have hk : k ≤ K := by simpa using h
    have hnot : a ∉ T := fun ht =>
      (mem_sdiff.mp (hT ht)).2 (hood_mono π u B hk ha)
    simp [heat, hnot]
  | succ i ih =>
    rw [heat]
    apply step_zero π u (hood π u B k) _ _ a ha
    exact ih (k+1) (by omega)

variable [Nonempty I]

/-- The energy drop is unconditional. We only need the gap for a finite
window, so this lemma instantiates the abstract orbit at gap zero. -/
theorem energy_drop (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    (T : Finset A) :
    Sec7.Smooth.Orbit (heat π u T) (fun i => energy π u (heat π u T i)) 0 0 := by
  apply Sec7.Smooth.laplacian_orbit (ev (act π) (lazyD u)) (heat π u T) _
    (lazy_form (act_iso π) u) (fun i => heat.eq_2 _ _ _ _) _
  · intro v w
    rw [ev_adjoint (act_iso π), adj_lazy u σ hs]
  · intro i
    rw [zero_mul, sub_zero]
    exact sq_nonneg _

theorem heat_norm (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    (T : Finset A) (K : ℕ) : ‖heat π u T K‖ ^ 2 ≤ (T.card : ℝ) := by
  induction K with
  | zero => exact (indicator_norm T).le
  | succ k ih =>
    have hor := energy_drop π u σ hs T
    have hl := hor.drop k
    rw [heat_step] at hl
    have hp := hor.nonneg (k+1)
    have hp' := hor.nonneg k
    unfold energy at hl hp hp'
    rw [heat, norm_sub_sq_real]
    linarith only [hl, hp, hp', ih]

variable [Fintype J] {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

omit [Nonempty I] in
/-- Exact gap throughout the finite window with no dependence on the
number of vertices in the ambient permutation model. -/
theorem heat_gap (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    (hz : SOS R (lazyD u) κ z) (T : Finset A) (K : ℕ)
    (hT : T ⊆ univ \ hood π u (bad π R (residual R (lazyD u) κ z)) K)
    (i : ℕ) (hi : i ≤ K) :
    κ * energy π u (heat π u T i) ≤
      dist (heat π u T (i+1)) (heat π u T i) ^ 2 := by
  let x := heat π u T i
  have hzero := residual_zero π _ hz.vanish x
    (heat_zero π u _ T K hT i 0 (by simpa using hi))
  have he := residual_pairing (act_iso π) (adj_lazy u σ hs) κ z x
  rw [hzero, inner_zero_right] at he
  have hn : 0 ≤ ∑ j, ‖ev (act π) (liftPoly R (z j)) x‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [heat_step]
  unfold energy
  dsimp only [x] at he hn
  linarith only [he, hn]

/-- The complement of the exceptional neighborhood supplies *all* the
path assumptions of the abstract partition result. -/
theorem partition (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    (hz : SOS R (lazyD u) κ z) (hk : 0 < κ) (hk' : κ ≤ 1) (K : ℕ) :
    let q := (Fintype.card I : ℝ)
    let r := Real.sqrt (1-κ)
    let h := q / (16 * ((1-r)⁻¹) ^ 2)
    let W := weight π u
    let X := univ \ hood π u (bad π R (residual R (lazyD u) κ z)) K
    ∃ P : Finset (Finset A), Partitions X P ∧ (∀ J ∈ P, Expands (cut W) h J) ∧
      ∑ J ∈ P, outgoing W J ≤ outgoing W X +
        (4/3) * (16 * q * r ^ K) * (X.card : ℝ) := by
  intro q r h W X
  refine partition_of_local_gap (X := V) W (weight_nn π u) X K hk hk'
    (Nat.cast_pos.mpr Fintype.card_pos) (row π u) (col π u) ?_
  intro T ht _
  have hor := energy_drop π u σ hs T
  refine ⟨heat π u T, fun i => energy π u (heat π u T i), fun a => heat π u T K a,
    fun i _ => hor.nonneg i, fun i _ => hor.drop i,
    fun i hi => heat_gap π u σ hs hz T K ht i hi.le, ?_, ?_,
    cut_energy π u T, indicator_distance T _, (edge_energy π u _).le⟩
  · exact (lazy_form (act_iso π) u (indicator T)).2.trans_eq (indicator_norm T)
  · rw [← count_norm]
    exact heat_norm π u σ hs T K


end Sec7.LocalGap
