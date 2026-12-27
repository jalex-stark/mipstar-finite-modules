import FiniteModules.Steinberg
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! The real Hilbert space estimates for block subgroups. -/
noncomputable section
namespace FiniteModules.Displacement
open Published Sec5.Linearize Improve.Bit.Canonical
open scoped InnerProductSpace
variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : G →* Module.End ℝ E}

lemma iso (hρ : orthogonal ρ) (g : G) (x y : E) : ‖ρ g x - ρ g y‖ = ‖x-y‖ :=
  by rw [← map_sub,hρ]

lemma continuous (hρ : orthogonal ρ) (g : G) : Continuous (ρ g) :=
  (show Isometry (ρ g) from Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm,dist_eq_norm,iso hρ]).continuous

lemma mul (hρ : orthogonal ρ) (g h : G) (x : E) :
    ‖ρ (g*h) x - x‖ ≤ ‖ρ g x - x‖ + ‖ρ h x - x‖ := by
  rw [map_mul,Module.End.mul_apply,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ρ g x) _).trans_eq
    (by rw [iso hρ])

lemma inv (hρ : orthogonal ρ) (g : G) (x : E) :
    ‖ρ g⁻¹ x - x‖ = ‖ρ g x - x‖ := by
  rw [← iso hρ g,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,
    norm_sub_rev]

lemma shift (hρ : orthogonal ρ) (g : G) (x y : E) :
    ‖ρ g y - y‖ ≤ ‖ρ g x - x‖ + 2 * ‖x - y‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (ρ g y) (ρ g x) y
  rw [iso hρ,norm_sub_rev y x] at h₁
  linarith only [h₁,norm_sub_le_norm_sub_add_norm_sub (ρ g x) x y]

lemma comm (hρ : orthogonal ρ) (g h : G) (x : E) (hh : ρ h x = x) :
    ‖ρ (g*h*(h*g)⁻¹) x - x‖ ≤ 2 * ‖ρ g x - x‖ := by
  have h' := mul hρ (g*h) (h*g)⁻¹ x
  rw [inv hρ] at h'
  have hz : ‖ρ h x - x‖ = 0 := by rw [hh,sub_self,norm_zero]
  linarith only [h',mul hρ h g x,mul hρ g h x,hz]

lemma off_bound {x y : E} (hx : offFixed ρ x) (hy : ∀ g, ρ g y = y) :
    ‖x‖ ≤ ‖x-y‖ := by
  have he := norm_sub_sq_real x y
  rw [hx y hy] at he
  nlinarith [sq_nonneg ‖y‖,norm_nonneg (x-y)]

variable [CompleteSpace E]

theorem project (hρ : orthogonal ρ) (x : E) :
    ∃ y, (∀ g, ρ g y = y) ∧ offFixed ρ (x-y) := by
  let P : Submodule ℝ E := {
    carrier := {v | ∀ g, ρ g v = v}
    zero_mem' := fun g => map_zero _
    add_mem' := fun ha hb g => by rw [map_add,ha g,hb g]
    smul_mem' := fun a v hv g => by rw [map_smul,hv g] }
  have hc : IsClosed (P : Set E) := by
    change IsClosed {v | ∀ g, ρ g v = v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous hρ g) continuous_id
  obtain ⟨y,hy,he⟩ := P.exists_norm_eq_iInf_of_complete_subspace hc.isComplete x
  exact ⟨y,hy,(Submodule.norm_eq_iInf_iff_real_inner_eq_zero P hy).mp he⟩

/-- Minimize norm on an intersection of closed balls. Every isometry
preserving this set fixes the minimizer, even if the inclusion is one-way. -/
theorem orbit (hρ : orthogonal ρ) (P : Subgroup G) (x : E) (b : ℝ)
    (hx : ∀ g ∈ P, ‖ρ g x - x‖ ≤ b) :
    ∃ y, ‖x-y‖ ≤ b ∧ (∀ g ∈ P, ρ g y = y) ∧
      ∀ a : G, ρ a x = x → (∀ g ∈ P, a⁻¹*g*a ∈ P) → ρ a y = y := by
  let K : Set E := {v | ∀ g ∈ P, ‖ρ g v - x‖ ≤ b}
  have kc : IsClosed K := by
    unfold K
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_le ((continuous hρ g).sub continuous_const).norm continuous_const
  have kv : Convex ℝ K := by
    intro y hy z hz a c ha hc hac g hg
    have he : ρ g (a • y + c • z) - x = a • (ρ g y - x) + c • (ρ g z - x) := by
      rw [map_add,map_smul,map_smul,smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hac,one_smul]
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hc]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hy g hg) ha)
      (mul_le_mul_of_nonneg_left (hz g hg) hc)).trans_eq (by rw [← add_mul,hac,one_mul])
  obtain ⟨y,hy,hmin⟩ := exists_norm_eq_iInf_of_complete_convex (K := K) ⟨x,hx⟩ kc.isComplete kv 0
  have unique (a : G) (ha : ρ a y ∈ K) : ρ a y = y := by
    have hi := (norm_eq_iInf_iff_real_inner_le_zero kv hy).mp hmin _ ha
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hi
    have he := norm_sub_sq_real y (ρ a y)
    rw [hρ a] at he
    exact (sub_eq_zero.mp (norm_eq_zero.mp (show ‖y - ρ a y‖ = 0 by
      nlinarith [norm_nonneg (y - ρ a y)]))).symm
  refine ⟨y,?_,?_,?_⟩
  · simpa only [map_one,Module.End.one_apply,norm_sub_rev y] using hy 1 P.one_mem
  · intro a ha
    apply unique
    intro g hg
    rw [← Module.End.mul_apply,← map_mul]
    exact hy _ (P.mul_mem hg ha)
  · intro a fix normal
    apply unique
    intro g hg
    have h := hy _ (normal g hg)
    rw [← iso hρ a,fix,← Module.End.mul_apply,← map_mul,← mul_assoc,
      ← mul_assoc,mul_inv_cancel,one_mul,map_mul,Module.End.mul_apply] at h
    exact h

variable {S O : Type} {m : ℕ} {eqs : O → List S × Option (List S)}

lemma twice (r : Presented eqs) : r+r = 0 := by
  have h : (1 : Presented eqs) + 1 = 0 := by
    simpa using congrArg (algebraMap K (Presented eqs)) (by decide : (1:K) + 1 = 0)
  rw [← one_mul r,← add_mul,h,zero_mul]

/-- A deliberately loose polynomial majorant valid from rank zero.
This is the only place where the paper's radicals are estimated. -/
theorem ej_bound (d n : ℕ) : ejDenominator d n ≤ B d n := by
  have root (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ x+1 := by
    nlinarith only [Real.sq_sqrt hx,sq_nonneg (Real.sqrt x - 1),hx]
  unfold ejDenominator B
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith only [root (2*d) (by positivity),root (3*n) (by positivity),
    root 2 (by norm_num),sq_nonneg ((d:ℝ)+n),hd,hn]

lemma self_inv (L : Improve.Bit.System m (Presented eqs) G) {i j : Fin m} (ij : i ≠ j)
    (r : Presented eqs) : (L.x i j r)⁻¹ = L.x i j r := by
  exact inv_eq_of_mul_eq_one_right (by rw [← L.root_add ij,twice,Roots.zero L ij])

theorem block [Fintype S] (ej : EJPropertyT) (hl : Long eqs)
    (L : Improve.Bit.System m (Presented eqs) G)
    (hρ : orthogonal ρ) (x : E) (ε : ℝ) (he : 0 ≤ ε)
    (hd : ∀ i j, i ≠ j → ∀ s, ‖ρ (L.x i j (coeff eqs s)) x - x‖ ≤ ε) :
    ∃ y, (∀ i j, i ≠ j → ∀ r, ρ (L.x i j r) y = y) ∧
      ‖x-y‖ ≤ B (Fintype.card S) m * ε := by
  letI := nontrivial_ring hl
  obtain ⟨φ,hφ⟩ := Roots.extend L
  let π := ρ.comp φ
  have ho : orthogonal π := fun g => hρ _
  obtain ⟨y,hy,hxy⟩ := project ho x
  have hyp (i j) (ij : i ≠ j) (r) : ρ (L.x i j r) y = y := by
    rw [← hφ i j ij]
    exact hy _
  refine ⟨y,hyp,le_trans (ej _ _ _ (RingData.generated eqs) m (le_trans (by decide) L.rank)
    E π ho _ hxy ε he ?_) (mul_le_mul_of_nonneg_right (ej_bound _ _) he)⟩
  rintro g ⟨i,j,r,ij,hr,rfl⟩
  change ‖ρ (φ (Roots.x i j r)) (x-y) - (x-y)‖ ≤ ε
  rw [hφ i j ij,map_sub,hyp _ _ ij,sub_sub_sub_cancel_right]
  rcases hr with rfl | ⟨s,rfl⟩
  · exact hd _ _ ij none
  · exact hd _ _ ij (some ((Fintype.equivFin S).symm s))

end FiniteModules.Displacement
