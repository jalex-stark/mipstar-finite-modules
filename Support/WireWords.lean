import Support.WireComplete
import Support.WireSound
import Support.ChainEquality

/-! A compiler for arbitrary finite systems of bounded signed word
equalities. Its gap depends only on word width and the input gap. -/
noncomputable section
namespace Wire
open Finset Gadget Joint MIPStar.Connes.AltPort
variable {Q Ω : Type} [Fintype Ω]

def Yes (G : Play.Game Q A Ω) :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n)
    (s : Play.State Q A n n), s.loss G = 0

def Reject (G : Play.Game Q A Ω) (ε : ℝ) :=
  ∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (s : Play.State Q A n m), ε ≤ s.loss G

theorem rejection [Fintype Q] {G : Play.Game Q A Ω} {δ : ℝ}
    (hd : 0 ≤ δ) (low : Play.Lower G δ) : Reject G (Play.gap A δ) :=
  fun _ _ _ _ _ _ => Play.sound hd low

namespace Words
variable {E L : Type} [Fintype E] (q : E → Word.Equality L) (w : Law E)
abbrev system := Word.Equality.toWord q
abbrev binary := Word.split (system q)
def sample : Law (Word.Index (system q)) :=
  ⟨Chain.sample (system q) w.μ,Chain.sample_nn _ _ w.nn,Chain.sample_total _ _ w.total⟩

def compile := game (binary q) (sample q w)

def mean {d : ℕ} (u : L → UnitaryMatrix d) := ∑ e, w.μ e * Chain.equalityLoss (q e) u

theorem complete {d : ℕ} [NeZero d] (u : L → UnitaryMatrix d) (hz : mean q w u = 0) :
    Yes (compile q w) := by
  have h : (∑ i, (sample q w).μ i * Chain.loss (binary q i)
      (Chain.extend (system q) u)) = 0 := by
    rw [show (sample q w).μ = Chain.sample (system q) w.μ from rfl,
      binary,system,Chain.equality_extend]
    refine sum_eq_zero fun e _ => ?_
    by_cases he : w.μ e = 0
    · rw [he,zero_div,zero_mul]
    have b := support (fun j => Chain.equalityLoss (q j) u) w
      (fun _ => (Sec7.matrixTrace _).nn _) hz e he
    change Chain.equalityLoss (q e) u = 0 at b
    rw [b,mul_zero]
  obtain ⟨s,hs⟩ := perfect _ _ _ h
  exact ⟨space d,inferInstance,inferInstance,inferInstance,s,hs⟩

def width (b : ℕ) := ∀ e, (q e).lhs.length + (q e).rhs.length ≤ b

def hard (δ : ℝ) := ∀ n : ℕ, 0 < n → ∀ u : L → UnitaryMatrix n, δ ≤ mean q w u

theorem split {δ : ℝ} (low : hard q w δ) {b : ℕ} (len : width q b) :
    Hard (binary q) (sample q w) (δ / ((b:ℝ) + 1)^2) := by
  intro n hn u
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (low n hn (Chain.original (system q) u)).trans
    (Chain.equality_bound q w.μ w.nn b len u)

theorem gap (b : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {E L : Type} [Fintype E]
      (q : E → Word.Equality L) (w : Law E), width q b → hard q w δ →
        Play.Lower (compile q w) τ := by
  obtain ⟨τ,pos,h⟩ := transfer (show 0 < δ / ((b:ℝ)+1)^2 by positivity)
  exact ⟨τ,pos,fun q w len low => h _ _ (split q w low len)⟩

end Words
end Wire
