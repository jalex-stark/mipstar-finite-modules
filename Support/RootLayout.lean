import Support.RootRoute
import Support.RootFrob

/-! A directed cycle of binary blocks. Extra coordinates are sources
only, so that every arrow ends in an allowed column. -/
noncomputable section
namespace RootCycle
open RootSOS Improve.Bit.Canonical Axial YesRead
variable {m k : ℕ} {V E Y O T : Type} {p : Fin m → Prop}

structure Layout (V E : Type) (k : ℕ) (p : Fin m → Prop) where
  b : V → Fin k ↪ Fin m
  z : E → Unit ↪ Fin m
  apart : ∀ i j, i ≠ j → ∀ a c, b i a ≠ b j c
  extra : ∀ e j a c, z e a ≠ b j c
  source : ∀ i, (∃ v a, b v a = i) ∨ (∃ e a, z e a = i)
  allowed : ∀ v a, p (b v a)
  target : ∀ j, p j → ∃ v a, b v a = j
  rot : V → V
  step : ∀ i, i ≠ rot i
  twice : ∀ i, i ≠ rot (rot i)
  covers : ∀ i j, ∃ n : ℕ, n ≤ 3 ∧ rot^[n] i = j
  start : V
  degree : 2 ≤ k

abbrev Mat (m : ℕ) (R : Type) [Ring R] := (Matrix (N m) (N m) R)ˣ

def tr {R : Type} [Ring R] {i j : Fin m} (h : i ≠ j) (r : R) : Mat m R :=
  root ((frame m).e.injective.ne h) r

variable (eqs : O → List Y × Option (List Y))
def Covers (p : Fin m → Prop) (x : T → Mat m (Sec5.Linearize.Presented eqs)) (L : ℕ) :=
  ∀ i j : Fin m, ∀ h : i ≠ j, p j → ∀ s, Reaches x L (tr h (coeff eqs s))

def Supported (p : Fin m → Prop) (x : T → Mat m (Sec5.Linearize.Presented eqs)) :=
  ∀ t, ∃ (i j : Fin m) (h : i ≠ j) (s : Option Y), p j ∧ x t = tr h (coeff eqs s)

namespace Layout
variable (g : Layout V E k p) (x : T → Mat m (Sec5.Linearize.Presented eqs))

theorem other (v : V) (i : Fin m) : ∃ a, i ≠ g.b v a := by
  let u : Fin k := ⟨0,by have := g.degree; omega⟩
  let w : Fin k := ⟨1,by have := g.degree; omega⟩
  by_cases h : i = g.b v u
  · exact ⟨w,h ▸ (g.b v).injective.ne (show u ≠ w by simp [u,w])⟩
  exact ⟨u,h⟩

theorem routes
    (reg : ∀ v a c s, Reaches x k (tr (g.apart _ _ (g.step v) a c) (coeff eqs s)))
    (sp : ∀ e a c s, Reaches x k (tr (g.extra e g.start a c) (coeff eqs s))) :
    Covers eqs p x (64*k) := by
  intro i j ij pj s
  obtain ⟨v,c,rfl⟩ := g.target j pj
  have first : ∃ u, ∀ b, ∀ h : i ≠ g.b u b, Reaches x k (tr h (coeff eqs s)) := by
    rcases g.source i with ⟨z,a,rfl⟩|⟨e,a,rfl⟩
    · exact ⟨g.rot z,fun b _ => reg z a b s⟩
    · exact ⟨g.start,fun b _ => sp e a b s⟩
  obtain ⟨u,hu⟩ := first
  have path (n : ℕ) : ∀ b, ∀ h : i ≠ g.b (g.rot^[n] u) b,
      Reaches x (4^n*k) (tr h (coeff eqs s)) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul,Function.iterate_zero_apply] using hu
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro b h
      obtain ⟨a,ha⟩ := g.other (g.rot^[n] u) i
      have e := g.apart _ _ (g.step (g.rot^[n] u)) a b
      have r := Reaches.chain ((frame m).e.injective.ne ha) ((frame m).e.injective.ne e)
        ((frame m).e.injective.ne h) (coeff eqs s) (ih a ha) (reg _ a b none)
      refine r.mono ?_
      have hn : k ≤ 4^n*k := Nat.le_mul_of_pos_left _ (by positivity)
      rw [pow_succ',mul_assoc]
      omega
  obtain ⟨n,hn,rfl⟩ := g.covers u v
  exact (path n c ij).mono (Nat.mul_le_mul_right _ (by
    exact Nat.pow_le_pow_right (by decide : 0 < 4) hn))

end Layout
end RootCycle
