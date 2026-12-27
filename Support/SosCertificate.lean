import Support.SosGlobal
import Support.SosNormalize

/-! A property (T) certificate by finite axis pairs, in the precise
normalization of the three group-algebra hypotheses in GapChecks.
The proof needs neither an orthogonality theorem nor a Positivstellensatz. -/

noncomputable section
namespace RootSOS
open Sec7 Sec7.Certificate Finset
variable {A K G : Type} [Fintype A] [Nonempty A] [Field K] [Fintype K] [Group G]

def radius (K : Type) [Fintype K] : ℝ := (Real.sqrt (Fintype.card K))⁻¹

lemma angle_pos : 0 < radius K := by unfold radius; positivity

lemma angle_sq : radius K * radius K = (Fintype.card K : ℝ)⁻¹ := by
  rw [radius,← mul_inv,Real.mul_self_sqrt (by positivity)]

lemma angle_le : radius K ≤ 1 := by
  have h : (1:ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h)

def gap (A K : Type) [Fintype A] [Fintype K] := factor A * margin A (radius K)

lemma gap_pos (size : (Fintype.card A - 1)^2 < Fintype.card K) : 0 < gap A K := by
  have ha : 1 ≤ Fintype.card A := Fintype.card_pos
  have t : ((Fintype.card A : ℝ) - 1)^2 < Fintype.card K := by
    have v : ((↑(Fintype.card A - 1) : ℝ))^2 < Fintype.card K := by exact_mod_cast size
    simpa only [Nat.cast_sub ha,Nat.cast_one] using v
  have lt : (Fintype.card A : ℝ) - 1 < Real.sqrt (Fintype.card K) := Real.lt_sqrt_of_sq_lt t
  apply mul_pos (by unfold factor; positivity : 0 < factor A)
  rw [margin,radius,sub_pos,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul]
  exact lt

lemma local_fee {x y : K → G} (hx : Axis x) (hy : Axis y) (p : Pair x y) :
    Pos (fee (radius K) (1-mean x) (1-mean y)) := by
  rcases p with h | ⟨z,hz,zx,zy,e⟩
  · exact comm_fee hx.proj hy.proj angle_pos.le (mean_comm h)
  · have az : Axis z := hz
    refine split_fee hx.proj hy.proj angle_pos angle_le az.proj (mean_comm zx)
      (mean_comm zy) (mean_fix az e) ?_
    rw [angle_sq]
    exact compress hx hy az e

omit [Nonempty A] in
lemma global_fee (x : A → K → G) (add : ∀ i, Axis (x i))
    (pair : ∀ i j, i ≠ j → Pair (x i) (x j)) :
    let d := factor A • ∑ i, (1 - mean (x i))
    Pos (d*d - gap A K • d) := by
  let d := ∑ i, (1 - mean (x i))
  have h := total (fun i => 1-mean (x i)) (radius K) (fun i => (add i).proj.opp)
    (fun i j hij => local_fee (add i) (add j) (pair i j hij))
  change Pos ((factor A • d)*(factor A • d) - gap A K • (factor A • d))
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,gap,smul_smul,
    show factor A * margin A (radius K) * factor A =
      factor A * factor A * margin A (radius K) by ring,← smul_smul (factor A * factor A),
    ← smul_sub]
  exact h.smul (mul_self_nonneg _)

theorem exact_certificate (R : Set (FreeGroup (A × K))) (x : A → K → PresentedGroup R)
    (defn : ∀ i a, PresentedGroup.mk R (FreeGroup.of (i,a)) = x i a)
    (add : ∀ i a b, x i (a+b) = x i a * x i b)
    (pair : ∀ i j, i ≠ j → Pair (x i) (x j)) :
    ∃ (J : Type) (_ : Fintype J) (z : J → GA (PresentedGroup R)),
      SOS R (lazyD (Decompose.signed (A × K))) (gap A K) z := by
  obtain ⟨J,f,z,h⟩ := global_fee x add pair
  exact ⟨J,f,z,by rw [SOS,normalize R x defn add]; exact h⟩

theorem certificate (R : Set (FreeGroup (A × K))) (x : A → K → PresentedGroup R)
    (defn : ∀ i a, PresentedGroup.mk R (FreeGroup.of (i,a)) = x i a)
    (add : ∀ i a b, x i (a+b) = x i a * x i b)
    (pair : ∀ i j, i ≠ j → Pair (x i) (x j))
    (size : (Fintype.card A - 1)^2 < Fintype.card K) :
    ∃ (κ : ℝ) (J : Type) (_ : Fintype J) (z : J → MonoidAlgebra ℝ (PresentedGroup R)),
      0 < κ ∧ SOS R (lazyD (Decompose.signed (A × K))) κ z := by
  obtain ⟨J,f,z,h⟩ := exact_certificate R x defn add pair
  exact ⟨gap A K,J,f,z,gap_pos size,h⟩

end RootSOS
