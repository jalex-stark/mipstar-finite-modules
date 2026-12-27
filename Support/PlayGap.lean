import Support.PlayGeneral

/-! A uniform, explicit soundness bound. Only |A| and the tracial
lower bound enter the estimate. A mixture can use different measurements
and local dimensions in each component. -/
noncomputable section
namespace Play
open Matrix Finset MIPStar.Connes.AltPort
variable {Q A Ω : Type} [Fintype A] [Fintype Ω]

def factor (A : Type) [Fintype A] := 4 * (Real.sqrt (192 * Game.count A ^ 2) + 24)
def gap (A : Type) [Fintype A] (δ : ℝ) := (δ / factor A) ^ 2

lemma positive (A : Type) [Fintype A] : 0 < factor A := by unfold factor; positivity

theorem gap_pos {δ : ℝ} (h : 0 < δ) : 0 < gap A δ :=
  pow_pos (div_pos h (positive A)) _

theorem invert {δ t : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : δ ≤ 4 * penalty A t) : gap A δ ≤ t := by
  have l : t ≤ Real.sqrt t := by
    nlinarith only [ht,Real.sq_sqrt ht,Real.sqrt_nonneg t,mul_le_of_le_one_right ht hu]
  have b : δ / factor A ≤ Real.sqrt t := by
    rw [div_le_iff₀ (positive A),factor,mul_comm (Real.sqrt t)]
    unfold penalty at h
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 192 * Game.count A ^ 2)] at h
    linarith only [l,h]
  exact (pow_le_pow_left₀ (div_nonneg hd (positive A).le) b 2).trans_eq (Real.sq_sqrt ht)

def Lower (G : Game Q A Ω) (δ : ℝ) :=
  ∀ (d : ℕ), 0 < d → ∀ (W : Index Q A → UnitaryMatrix d) (b : Q → ℝ),
    (∀ i, (W i).val.IsHermitian) → (∀ q, ContextCost W q (b q)) → δ ≤ tracialLoss G W b

variable [Fintype Q] [Nonempty A] {G : Game Q A Ω} {δ : ℝ}

theorem sound {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (hd : 0 ≤ δ) (low : Lower G δ) (s : State Q A n m) : gap A δ ≤ s.loss G := by
  obtain ⟨d,hd',_,W,b,hW,hb,h⟩ := extract_povm G s
  have ok := State.valid G s
  exact invert hd ok.1 ok.2 ((low d hd' W b hW hb).trans h)

theorem mixed {I : Type} [Fintype I] (hd : 0 ≤ δ) (low : Lower G δ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1)
    (n m : I → ℕ) (s : ∀ i, State Q A (Fin (n i)) (Fin (m i))) :
    gap A δ ≤ ∑ i, w i * (s i).loss G := by
  calc
    _ = ∑ i, w i * gap A δ := by rw [← Finset.sum_mul,sum,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sound hd low (s i)) (hw i)

end Play
