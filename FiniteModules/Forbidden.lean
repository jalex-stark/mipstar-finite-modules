import FiniteModules.Tensor

/-! Lose if any of the hidden comparisons or either synchronization
branch fails. Distinct tickets can address the same question pair. -/
noncomputable section
namespace FiniteModules.Forbidden
open Finset
open scoped Classical
variable {Q A Ω : Type} [Fintype A] [Fintype Ω] (G : Play.Game Q A Ω)

def fails (x y : Play.Index Q A) (q r : Q) (a b : A) : Prop :=
  (q = x.1 ∧ r = x.1 ∧ a ≠ b) ∨ (q = y.1 ∧ r = y.1 ∧ a ≠ b) ∨
  (q = x.1 ∧ r = y.1 ∧ x.2 a ≠ y.2 b)

def forbidden (q r : Q) (a b : A) := ∃ t, fails (G.l t) (G.r t) q r a b

theorem miss_bounds (p : A → A → ℝ) (R : A → A → Prop)
    (hn : ∀ i j, 0 ≤ p i j) :
    0 ≤ Play.miss p R ∧ ∀ i j, ¬ R i j → p i j ≤ Play.miss p R := by
  let g := fun i j => if R i j then 0 else p i j
  have hg (i j) : 0 ≤ g i j := by unfold g; split <;> simp [hn]
  have hk (i) : 0 ≤ ∑ j, g i j := sum_nonneg fun j _ => hg i j
  refine ⟨sum_nonneg fun i _ => hk i, fun i j h => ?_⟩
  have a := single_le_sum (f:=g i) (fun t _ => hg i t) (mem_univ j)
  rw [show g i j = p i j from if_neg h] at a
  exact a.trans (single_le_sum (fun t _ => hk t) (mem_univ i))

theorem miss_le (p : A → A → ℝ) (R : A → A → Prop)
    {z : ℝ} (hz : 0 ≤ z) (h : ∀ i j, ¬ R i j → p i j ≤ z) :
    Play.miss p R ≤ (Fintype.card A : ℝ) ^ 2 * z := by
  calc
    _ ≤ ∑ _i : A, ∑ _j : A, z := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split
      · exact hz
      · next hn => exact h i j hn
    _ = _ := by simp [pow_two,mul_assoc]

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (s : Play.State Q A n m)

def fee (t : Ω) :=
  (Play.miss (s.joint (G.l t).1 (G.l t).1) Eq +
   Play.miss (s.joint (G.r t).1 (G.r t).1) Eq +
   Play.miss (s.joint (G.l t).1 (G.r t).1)
    (fun a b => (G.l t).2 a = (G.r t).2 b)) / 3

theorem upper {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ q r a b, forbidden G q r a b → s.joint q r a b ≤ z) :
    s.loss G ≤ (Fintype.card A : ℝ)^2 * z := by
  have k (t : Ω) : fee G s t ≤ (Fintype.card A : ℝ)^2 * z := by
    have l := miss_le (s.joint (G.l t).1 (G.l t).1) Eq hz
      (fun i j e => h _ _ _ _ ⟨t,.inl ⟨rfl,rfl,e⟩⟩)
    have r := miss_le (s.joint (G.r t).1 (G.r t).1) Eq hz
      (fun i j e => h _ _ _ _ ⟨t,.inr (.inl ⟨rfl,rfl,e⟩)⟩)
    have c := miss_le (s.joint (G.l t).1 (G.r t).1)
      (fun a b => (G.l t).2 a = (G.r t).2 b) hz
      (fun i j e => h _ _ _ _ ⟨t,.inr (.inr ⟨rfl,rfl,e⟩)⟩)
    unfold fee
    linarith only [l,r,c]
  calc
    _ ≤ ∑ t, G.μ t * ((Fintype.card A : ℝ)^2 * z) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (k t) (G.nn t)
    _ = _ := by rw [← sum_mul,G.total,one_mul]

theorem perfect [Fintype Q] (pos : ∀ t, 0 < G.μ t) (hs : s.loss G = 0)
    {q r : Q} {a b : A} (h : forbidden G q r a b) : s.joint q r a b = 0 := by
  obtain ⟨t,ht⟩ := h
  have l (u : Ω) := miss_bounds _ Eq (Tensor.nonneg s (G.l u).1 (G.l u).1)
  have r' (u : Ω) := miss_bounds _ Eq (Tensor.nonneg s (G.r u).1 (G.r u).1)
  have c (u : Ω) := miss_bounds _ (fun a b => (G.l u).2 a = (G.r u).2 b)
    (Tensor.nonneg s (G.l u).1 (G.r u).1)
  have nn (u : Ω) : 0 ≤ fee G s u := div_nonneg
    (add_nonneg (add_nonneg (l u).1 (r' u).1) (c u).1) (by norm_num)
  have z : ∑ u, G.μ u * fee G s u = 0 := hs
  have ht' := (sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg (G.nn u) (nn u))).mp z
    t (mem_univ _)
  have hz := (mul_eq_zero.mp ht').resolve_left (pos t).ne'
  unfold fee at hz
  apply le_antisymm _ (Tensor.nonneg s _ _ _ _)
  rcases ht with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · linarith only [hz,(r' t).1,(c t).1,(l t).2 a b h]
  · linarith only [hz,(l t).1,(c t).1,(r' t).2 a b h]
  · linarith only [hz,(l t).1,(r' t).1,(c t).2 a b h]

end FiniteModules.Forbidden
