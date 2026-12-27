import FiniteModules.Power
import Support.WireWords

/-! Quantitative transfer, uniform in all parameters of the signed word
system except its displayed width. The polynomial exponent is independent
even of the sampling law and the dimension. -/
noncomputable section
namespace FiniteModules.Decoder
open Sec7.Smooth Filter Wire Gadget Finset MIPStar.Connes.AltPort

def Good (r : ℕ) :=
  ∀ K : ℕ, r+2 ≤ K → ∀ (s : Shape) (d : ℕ) (p : (test s).Loc → Row d),
    (test s).cost p ≤ 1 / (K:ℝ)^(r+1) → localLoss s p ≤ 1 / (K:ℝ)

theorem exponent : ∃ r : ℕ, Good r := by
  let X := fun s : Shape => Σ d : ℕ, (test s).Loc → Row d
  obtain ⟨r,h⟩ := Power.uniform (X := X) (fun s x => (test s).cost x.2)
    (fun s x => localLoss s x.2) (fun s x => (test s).nn x.2)
    (fun s k x low => rapid_zero (k:=k) s (D:=fun i => (x i).1) (fun i => (x i).2) low)
  exact ⟨r,fun K hk s d p => h K hk s ⟨d,p⟩⟩

theorem penalty {k : ℕ → ℕ} {a : ℕ → ℝ} (ha : Rapid atTop k a) :
    Rapid atTop k (fun i => 16 * Play.penalty Joint.A (a i)) :=
  (((ha.const_mul (192 * Play.Game.count Joint.A ^ 2)).sqrt).add (ha.const_mul 24)).const_mul 16

variable {E L : Type} [Fintype E] [Fintype L] {n m : Type}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem binary {r : ℕ} (hr : Good r) (q : E → Equation L) (w : Law E)
    (s : Play.State (Ask q) Joint.A n m) :
    ∃ d : ℕ, 0 < d ∧ ∃ (u : L → UnitaryMatrix d) (z : ℝ),
      0 ≤ z ∧ z = ∑ e, w.μ e * Chain.loss (q e) u ∧
      ∀ K : ℕ, r+2 ≤ K → 1 / (K:ℝ)^(r+1) * (z - 1 / (K:ℝ)) ≤
        16 * Play.penalty Joint.A (s.loss (game q w)) := by
  obtain ⟨d,hd,_,W,b,hW,hb,low⟩ := Play.extract_povm (game q w) s
  let p : Ask q → Row d := fun j =>
    ⟨Play.read W j,b j,(hb j).1,fun a => hW (j,a),(hb j).2⟩
  change Play.tracialLoss (game q w) (fun i => (p i.1).W i.2) (fun j => (p j).b) ≤ _ at low
  rw [collect] at low
  refine ⟨d,hd,global q p,_,?_,rfl,fun K hk => ?_⟩
  · exact sum_nonneg fun e _ => mul_nonneg (w.nn e) (Chain.loss_nn _ _)
  · have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
    apply (budget q w (by positivity) (by positivity) (hr K hk) p).trans
    linarith only [low]

theorem signed {r : ℕ} (hr : Good r) (q : E → Word.Equality L) (w : Law E)
    (s : Play.State (Ask (Words.binary q)) Joint.A n m)
    (b : ℕ) (width : Words.width q b) :
    ∃ d : ℕ, 0 < d ∧ ∃ (u : L → UnitaryMatrix d) (z : ℝ),
      0 ≤ z ∧ Words.mean q w u ≤ ((b:ℝ)+1)^2 * z ∧
      ∀ K : ℕ, r+2 ≤ K → 1 / (K:ℝ)^(r+1) * (z - 1 / (K:ℝ)) ≤
        16 * Play.penalty Joint.A (s.loss (Words.compile q w)) := by
  obtain ⟨d,h,u,z,hn,rfl,low⟩ := binary hr (Words.binary q) (Words.sample q w) s
  exact ⟨d,h,Chain.original (Words.system q) u,_,hn,
    Chain.equality_bound q w.μ w.nn b width u,low⟩

end FiniteModules.Decoder
