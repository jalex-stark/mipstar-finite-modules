import LeanMipstar.Game.Basic
import Support.Sec7.Smooth

/-! A sequence of arbitrary codes may repeat a single bad input. Use an
independent diverging scale, and choose finite strategies above strictly
smaller thresholds. No supremum is assumed attained. -/
noncomputable section
namespace FiniteModules
open MIPStar Filter Topology
open Nat.Partrec (Code)

def scale (b : Code → ℕ) (j : ℕ) (c : Code) := j + 2 + b c
def denominator (b : Code → ℕ) (j : ℕ) (c : Code) := scale b j c ^ (j + 1)

lemma denominator_pos (b : Code → ℕ) (j : ℕ) (c : Code) : 0 < denominator b j c := by
  unfold denominator scale
  positivity

lemma scale_top (b : Code → ℕ) (p : ℕ → Code) :
    Tendsto (fun j => scale b j (p j)) atTop atTop :=
  tendsto_atTop_mono (fun j => show j ≤ scale b j (p j) by unfold scale; omega) tendsto_id

lemma rapid_diagonal (b : Code → ℕ) (p : ℕ → Code) (e : ℕ → ℝ)
    (he : ∀ i, 0 ≤ e i) (hu : ∀ i, e i ≤ 1 / (denominator b i (p i) : ℝ)) :
    Sec7.Smooth.Rapid atTop (fun i => scale b i (p i)) e := by
  let k := fun i => scale b i (p i)
  have htop : Tendsto (fun i => (k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (scale_top b p)
  intro d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    htop.inv_tendsto_atTop (Eventually.of_forall fun i =>
      mul_nonneg (by positivity) (he i)) ?_
  filter_upwards [eventually_ge_atTop d] with i hi
  have hk : 1 ≤ (k i : ℝ) := by exact_mod_cast (show 1 ≤ k i by unfold k scale; omega)
  have hpos := zero_lt_one.trans_le hk
  have hu' : e i ≤ 1 / (k i : ℝ)^(i+1) := by
    simpa only [denominator,Nat.cast_pow,k] using hu i
  calc
    (k i : ℝ)^d * e i ≤ (k i : ℝ)^i * (1 / (k i : ℝ)^(i+1)) :=
      mul_le_mul (pow_le_pow_right₀ hk hi) hu' (he i) (by positivity)
    _ = (k i : ℝ)⁻¹ := by rw [pow_succ]; field_simp

abbrev Strategy (C : CGame) (d e : ℕ) :=
  QStrategy (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) (Fin d) (Fin e)

def loss {C : CGame} {d e : ℕ} (S : Strategy C d e) :=
  1 - C.toGame.winProb S.corr

def NoRapid (G : Code → CGame) (b : Code → ℕ) : Prop :=
  ∀ p : ℕ → Code, (∀ i, ¬ ((p i).eval 0).Dom) →
    ∀ (d e : ℕ → ℕ) (S : ∀ i, Strategy (G (p i)) (d i) (e i)),
    Sec7.Smooth.Rapid atTop (fun i => scale b i (p i)) (fun i => loss (C := G (p i)) (S i)) →
    False

theorem uniform_gap {G : Code → CGame} {b : Code → ℕ} (h : NoRapid G b) :
    ∃ j : ℕ, ∀ c : Code, ¬ (c.eval 0).Dom →
      (G c).qValue ≤ 1 - 1 / (denominator b j c : ℝ) := by
  by_contra! hn
  choose p hp hv using hn
  have hw (i) := (G (p i)).toGame.exists_qStrategy_fin_gt
    (c := 1 - 1 / (denominator b i (p i) : ℝ))
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast denominator_pos b i (p i)) |>.trans (by norm_num))) (hv i)
  choose d e S hS using hw
  refine h p hp d e S (rapid_diagonal b p _ ?_ ?_)
  · intro i
    exact sub_nonneg.mpr ((G (p i)).toGame.winProb_le_one (S i).corr_isProb)
  · intro i
    unfold loss
    linarith only [hS i]

end FiniteModules
