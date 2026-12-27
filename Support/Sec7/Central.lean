import Support.Sec7.Blocks

/-! The first error below sums over pieces, the second over *distinct labels*. -/
noncomputable section
open Finset
namespace Sec7.Resolution
variable {A ι J : Type*} [Ring A] [StarRing A] [Fintype ι] [Fintype J]
  (P : Resolution ι A) (t : Tr A)

lemma decompose (x : A) (u : ι → A) :
    bracket x (P.block u) =
      ((∑ i, bracket x (P.p i) * u i * P.p i) +
        ∑ i, P.p i * (u i * bracket x (P.p i))) +
          P.block (fun i => bracket x (u i)) := by
  simp only [block, bracket, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by noncomm_ring)

/-- Squared form of the commutator estimate. -/
theorem central (x : A) (w : J → A) (pick : ι → J) (hw : ∀ j, Un (w j)) :
    t.Q (bracket x (P.block fun i => w (pick i))) ≤
      8 * ∑ i, t.Q (bracket x (P.p i)) + 2 * ∑ j, t.Q (bracket x (w j)) := by
  let a (i) := bracket x (P.p i) * w (pick i)
  let b (i) := w (pick i) * bracket x (P.p i)
  have ha : t.Q (∑ i, a i * P.p i) ≤ ∑ i, t.Q (bracket x (P.p i)) := by
    rw [P.Q_right t a]
    exact sum_le_sum fun i _ =>
      (t.proj_right (P.proj i) _).trans (t.un_right (hw (pick i)) _).le
  have hb : t.Q (∑ i, P.p i * b i) ≤ ∑ i, t.Q (bracket x (P.p i)) := by
    rw [P.Q_left t b]
    exact sum_le_sum fun i _ =>
      (t.proj_left (P.proj i) _).trans (t.un_left (hw (pick i)) _).le
  rw [P.decompose]
  refine (t.plus _ _).trans ?_
  have hab := t.plus (∑ i, a i * P.p i) (∑ i, P.p i * b i)
  have hc := P.grouped t (fun j => bracket x (w j)) pick
  dsimp only [a,b] at ha hb hab
  linarith only [ha, hb, hab, hc]

/-- Off-diagonal error of a single fixed matrix. -/
theorem fixed (x : A) :
    t.Q (P.block (fun _ => x) - x) ≤ ∑ i, t.Q (bracket (P.p i) x) := by
  have he : P.block (fun _ => x) - x = ∑ i, bracket (P.p i) x * P.p i := by
    simp only [block, bracket, sub_mul, mul_assoc x, fun i => (P.proj i).sq,
      sum_sub_distrib, ← mul_sum, P.total, mul_one]
  rw [he, P.Q_right t (fun i => bracket (P.p i) x)]
  exact sum_le_sum fun i _ => t.proj_right (P.proj i) _

/-- The same projection cost, controlled by distance to *one* matrix
commuting with all the pieces. -/
lemma proj_cost (x y : A) (hy : ∀ i, y * P.p i = P.p i * y) :
    ∑ i, t.Q (bracket x (P.p i)) ≤ 4 * t.Q (x-y) := by
  have h (i) : bracket x (P.p i) = (x-y) * P.p i - P.p i * (x-y) := by
    simp only [bracket, sub_mul, mul_sub, hy, sub_sub_sub_cancel_right]
  have hr : ∑ i, t.Q ((x-y) * P.p i) = t.Q (x-y) := by
    rw [← P.Q_right t (fun _ => x-y), ← mul_sum, P.total, mul_one]
  calc
    _ ≤ ∑ i, (2 * t.Q ((x-y) * P.p i) + 2 * t.Q (P.p i * (x-y))) := by
      refine sum_le_sum fun i _ => ?_
      rw [h]
      exact t.minus _ _
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hr, P.split]; ring

end Sec7.Resolution
