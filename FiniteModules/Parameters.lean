import FiniteModules.Published
import Support.QuotCanonical
import Support.TailRank

/-! Rank and field for the *signed lists* actually passed to the transfer.
The order here is alphabet, rank, field, then an arbitrary input word. -/
noncomputable section
namespace FiniteModules.Parameters
open Improve.Bit.Canonical Filter Topology Polynomial

variable {m : ℕ} {S : Type}

def pairs (m : ℕ) : Pair m ≃ Σ j : Fin m, {i : Fin m // i ≠ j} where
  toFun p := ⟨p.val.2, p.val.1, p.property⟩
  invFun p := off p.2.property
  left_inv _ := rfl
  right_inv _ := rfl

def basePairs (b : Fin m) (S : Type) :
    Base S b ≃ (Σ j : {j : Fin m // j ≠ b}, {i : Fin m // i ≠ j.val}) × Option S where
  toFun p := (⟨⟨p.val.1.val.2,p.property⟩, p.val.1.val.1,p.val.1.property⟩,p.val.2)
  invFun p := ⟨(off p.1.2.property,p.2),p.1.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma without (b : Fin m) : Fintype.card {i : Fin m // i ≠ b} = m - 1 := by
  simp [Ne, Fintype.card_subtype_compl]

def qL (d m : ℕ) := 2 * (d+1) * m * (m-1)
def qP (d m : ℕ) := 2 * (d+1) * (m-1)^2

theorem lengthL (m : ℕ) (S : Type) [Fintype S] :
    Fintype.card (Letter m S ⊕ Letter m S) = qL (Fintype.card S) m := by
  simp only [Letter, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_congr (pairs m), Fintype.card_sigma, without]
  simp [qL]
  ring

theorem lengthP (b : Fin m) (S : Type) [Fintype S] :
    Fintype.card (Base S b ⊕ Base S b) = qP (Fintype.card S) m := by
  simp only [Fintype.card_sum, Fintype.card_congr (basePairs b S), Fintype.card_prod,
    Fintype.card_option, Fintype.card_sigma, without]
  simp [qP]
  ring

def D (d m : ℕ) := Published.B d (m-1) +
  2 * ((m-1 : ℕ) : ℝ) * (1 + 2 * Published.B d (m-1))

def invL (d m : ℕ) : ℝ := 8 * qL d m * Published.B d m ^ 2
def invP (d m : ℕ) : ℝ := 8 * qP d m * D d m ^ 2
def μ (d m : ℕ) := (invL d m)⁻¹
def ν (d m : ℕ) := (invP d m)⁻¹
def T (d m : ℕ) := invL d m + invP d m

lemma B_eq (d m : ℕ) : Published.B d m = Sec4.Rank.B d m := by
  norm_num [Published.B, Sec4.Rank.B]

lemma D_eq (d m : ℕ) : D d m = Sec4.Rank.D d m := by
  simp only [D, Sec4.Rank.D, B_eq]

lemma gap_bounds {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    0 < x⁻¹ ∧ x⁻¹ ≤ 1 ∧ 1 ≤ (x + y) * x⁻¹ := by
  have hp := zero_lt_one.trans_le hx
  refine ⟨inv_pos.mpr hp, inv_le_one_of_one_le₀ hx, ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
  exact le_add_of_nonneg_right (zero_le_one.trans hy)

lemma inverse_lower (d : ℕ) (hm : 5 ≤ m) : 1 ≤ invL d m ∧ 1 ≤ invP d m := by
  have hsub : 0 < m - 1 := by omega
  have hpos : 0 < m := by omega
  have hl : 1 ≤ qL d m := by change 0 < qL d m; unfold qL; positivity
  have hp : 1 ≤ qP d m := by change 0 < qP d m; unfold qP; positivity
  have hl' : 1 ≤ (qL d m : ℝ) := by exact_mod_cast hl
  have hp' : 1 ≤ (qP d m : ℝ) := by exact_mod_cast hp
  rw [invL, invP, B_eq, D_eq]
  exact ⟨one_le_mul_of_one_le_of_one_le (by linarith only [hl'])
      (one_le_pow₀ (Sec4.Rank.B_one d m)),
    one_le_mul_of_one_le_of_one_le (by linarith only [hp'])
      (one_le_pow₀ (Sec4.Rank.D_one d m))⟩

def Ready (d m : ℕ) : Prop :=
  5 ≤ m ∧ 0 < μ d m ∧ μ d m ≤ 1 ∧ 0 < ν d m ∧ ν d m ≤ 1 ∧
  1 ≤ T d m * μ d m ∧ 1 ≤ T d m * ν d m ∧
  72 * (16777216 * T d m ^ 4)^2 ≤ RankTail.N m

private def polynomialT (d : ℕ) : ℝ[X] :=
  let b := fun x : ℝ[X] => C 10000 * (1 + C (d:ℝ) + x)^2
  let D' := b (X-1) + C 2 * (X-1) * (1 + C 2 * b (X-1))
  let q := C 2 * (C (d:ℝ) + 1)
  C 8 * (q * X * (X-1)) * b X ^ 2 + C 8 * (q * (X-1)^2) * D' ^ 2

theorem ranks (d : ℕ) : ∀ᶠ n : ℕ in atTop, Ready d n := by
  let p : ℝ[X] := C 72 * (C 16777216 * (polynomialT d)^4)^2
  have h := (Sec4.Rank.polynomial_limit p).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop 5,h] with n hn hs
  have hn' : 1 ≤ n := by omega
  have ep : (polynomialT d).eval (n:ℝ) = T d n := by
    simp [polynomialT, T, invL, invP, qL, qP, D, Published.B, Nat.cast_sub hn']
  obtain ⟨hl,hp⟩ := inverse_lower d hn
  obtain ⟨a,b,c⟩ := gap_bounds hl hp
  obtain ⟨e,f,g⟩ := gap_bounds hp hl
  rw [add_comm] at g
  refine ⟨hn,a,b,e,f,c,g,?_⟩
  rw [div_lt_iff₀ (by positivity), one_mul] at hs
  simpa only [p, eval_mul, eval_C, eval_pow, ep, RankTail.N, Sec4.Characters.size] using hs.le

/-- One axis for each top row, then αβ, βζ, ζα(s) including the unit, and ζo. -/
abbrev Axis (m : ℕ) (S : Type) := Fin m ⊕ Unit ⊕ Unit ⊕ Option S ⊕ Unit
def axes (d m : ℕ) := m + d + 4

theorem lengthH (m : ℕ) (S : Type) [Fintype S] :
    Fintype.card (Axis m S) = axes (Fintype.card S) m := by
  simp [Axis, axes]
  omega

abbrev FieldOf (d m : ℕ) := GaloisField 2 (2 * axes d m * 2)

theorem field_large (d m : ℕ) :
    2 * (axes d m : ℝ) < Real.sqrt (Nat.card (FieldOf d m) : ℝ) := by
  have hp : 0 < axes d m := by unfold axes; omega
  rw [FieldOf, GaloisField.card _ _ (by positivity), pow_mul, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _)]
  exact_mod_cast Nat.lt_two_pow_self (n := 2 * axes d m)

end FiniteModules.Parameters
