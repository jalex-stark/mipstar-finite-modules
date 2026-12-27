import Support.SosWalk

/-! Axis parameters may be relabelled separately in each pair.
This also permits a semilinear change in one commutator argument. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate
variable {G K A : Type} [Group G] [Field K] [Fintype K] [Fintype A] [Nonempty A]

def Compatible (x y : K → G) :=
  ∃ σ τ : Equiv.Perm K, Axis (x ∘ σ) ∧ Axis (y ∘ τ) ∧ Pair (x ∘ σ) (y ∘ τ)

omit [Fintype K] in
lemma compatible {x y : K → G} (a : Axis x) (b : Axis y) (h : Pair x y) :
    Compatible x y := ⟨Equiv.refl _,Equiv.refl _,a,b,h⟩

omit [Field K] in
lemma mean_perm (x : K → G) (σ : Equiv.Perm K) : mean (x ∘ σ) = mean x :=
  congrArg ((Fintype.card K : ℝ)⁻¹ • ·) (Equiv.sum_comp σ (fun i => U (x i)))

lemma Compatible.local_fee' {x y : K → G} (h : Compatible x y) :
    Pos (fee (radius K) (1-mean x) (1-mean y)) := by
  obtain ⟨σ,τ,a,b,p⟩ := h
  simpa only [mean_perm] using local_fee a b p

theorem blocks (x : A → K → G) (add : ∀ i, Axis (x i))
    (pairs : ∀ i j, i ≠ j → Compatible (x i) (x j))
    (size : (Fintype.card A - 1)^2 < Fintype.card K) :
    Gap (walk (Function.uncurry x)) (gap A K) := by
  refine ⟨walk_self _,walk_pos _,walk_top _,?_,(gap_pos size).le⟩
  rw [axis_walk _ add,Below]
  have h := total (fun i => 1-mean (x i)) (radius K) (fun i => (add i).proj.opp)
    (fun i j hij => (pairs i j hij).local_fee')
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,gap,smul_smul,
    show factor A * margin A (radius K) * factor A =
      factor A * factor A * margin A (radius K) by ring,← smul_smul (factor A * factor A),
    ← smul_sub]
  exact h.smul (mul_self_nonneg _)

end RootSOS
