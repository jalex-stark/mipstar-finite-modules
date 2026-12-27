import Support.LiftBound

/-! Pass the matrix inequalities to the Hilbert completion used by ALT.
The density lemma is from scratch/connes/AltSpectral.lean. -/
noncomputable section
namespace AuxLift
open Filter Topology Finset Sec7 Sec7.Geometry MIPStar.Connes.AltInternality

theorem complement_gap {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : X → H) (hf : DenseRange f)
    (S : Submodule ℂ H) [S.HasOrthogonalProjection] (T : H →L[ℂ] H)
    {κ : ℝ} (p : 0 < κ) (a : ∀ x, ∃ y ∈ S,
      κ * dist (f x) y ^ 2 ≤ (inner ℂ (f x) (T (f x))).re) :
    ∀ v ∈ Sᗮ, κ * ‖v‖ ^ 2 ≤ (inner ℂ v (T v)).re := by
  have k (v : H) : κ * ‖v - S.starProjection v‖ ^ 2 ≤ (inner ℂ v (T v)).re := by
    refine hf.induction_on v ?_ ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    intro x
    obtain ⟨y,hy,h⟩ := a x
    rw [dist_eq_norm] at h
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ p.le
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Submodule.starProjection_minimal]
    exact ciInf_le (f := fun z : S => ‖f x - z.val‖)
      (by
        use (0 : ℝ)
        rintro a ⟨z,rfl⟩
        exact norm_nonneg _) ⟨y,hy⟩
  intro v hv
  have t : S.starProjection v = 0 := by
    change v ∈ S.starProjection.ker
    rw [Submodule.ker_starProjection]; exact hv
  simpa only [t,sub_zero] using k v

variable {d : ℕ → ℕ} [∀ i, NeZero (d i)] {S : Type} [Fintype S] [Nonempty S]
  (g : ∀ i, S → CMatrix (d i)) (hg : ∀ i j, Un (g i j))
  {C : ℝ} (L : Ultrafilter ℕ)
local notation "T" i => matrixTrace (Fin (d i))

set_option maxHeartbeats 1200000 in
theorem spectral (hc : 0 ≤ C) (gap : LimitGap (L : Filter ℕ) g C) :
    ∃ k : ℝ, MatrixMarkovSpectralGap d (U g hg) (hd d) L k := by
  let w := lazyMarkovWeight (Fintype.card S)
  have hw : 0 < w := lazyMarkovWeight_pos _
  let k := min (1/2 : ℝ) (w/(C+1))
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  have h1 : k < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hkc : k*C ≤ w := calc
    _ ≤ k*(C+1) := mul_le_mul_of_nonneg_left (by linarith) hk.le
    _ ≤ w := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨k,hk,h1,complement_gap _ (matrixHilbertEmbedding_dense d (hd d) L) _ _ hk ?_⟩
  intro x
  obtain ⟨X,rfl⟩ := matrixQuotientMk_surjective d (L : Filter ℕ) x
  obtain ⟨Y,cent,close⟩ := bounded g gap X
  have mem := (central g hg L Y).mpr cent
  refine ⟨_,matrixHilbertEmbedding_mem_relativeCommutantTraceSubspace d (U g hg) (hd d) L _ mem,?_⟩
  rw [← matrixMarkovEnergy_hilbert]
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto_of_tendsto
    (((matrixHilbertEmbedding_dist_tendsto d (hd d) L X Y).pow 2).const_mul k)
    ((energy_limit g hg L X).add_const ε)
  filter_upwards [close (ε/k) (by positivity)] with i hi
  rw [hs_sq] at hi
  have hh := mul_le_mul_of_nonneg_left hi hk.le
  rw [mul_add,mul_div_cancel₀ _ hk.ne',← mul_assoc,add_comm] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hkc (cost_nn _ _ _)) le_rfl)

end AuxLift
