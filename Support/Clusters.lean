import Support.Sec5.Net

/-! One strict improvement and a local distance estimate suffice to make
every greedy representative uniformly good. No iteration or limit action. -/
open Sec5
namespace FiniteClusters
variable {X : Type} [PseudoMetricSpace X] {E : X → ℝ} {δ r η : ℝ}

theorem rounding (q : Net E δ (2*r))
    (slack : 12*δ + 2*η < r) (small : η ≤ δ/2) (pos : 0 ≤ η)
    (localBound : ∀ x y, E x ≤ δ → E y ≤ δ → dist x y < r →
      dist x y ≤ 3 * (E x + E y) + η)
    (improve : ∀ x, E x ≤ δ → ∃ y, E y ≤ E x/2 + η ∧ dist x y ≤ 4 * E x + η) :
    (∀ x, E x ≤ δ → dist x (q.pick x) ≤ 6 * E x + η) ∧
    (∀ x : ↥q.points, E x ≤ 2 * η) ∧
    (∀ x y, E x ≤ δ → E y ≤ δ → dist x y < r → q.pick x = q.pick y) := by
  have tight (x : X) (hx : E x ≤ δ) : dist x (q.pick x) ≤ 6 * E x + η := by
    obtain ⟨hd, he⟩ := q.cover x hx
    have hi := localBound x _ hx (q.low (q.pick x)) (by linarith only [hd])
    linarith only [hi, he]
  have near (x y z : X) (hx : E x ≤ δ) (hy : E y ≤ δ) (hz : E z ≤ δ)
      (hxy : dist x y < r) (hyz : dist y z < r) : dist x z < r := by
    linarith only [dist_triangle x y z, localBound _ _ hx hy hxy,
      localBound _ _ hy hz hyz, hx, hy, hz, slack]
  refine ⟨tight, ?_, ?_⟩
  · intro x
    have hx := q.low x
    obtain ⟨y, he, hd⟩ := improve _ hx
    have hy : E y ≤ δ := by linarith only [he,hx,small]
    obtain ⟨hc, hl⟩ := q.cover y hy
    have h := near _ _ _ hx hy (q.low (q.pick y)) (by linarith) (by linarith)
    have heq : x = q.pick y := q.sep _ _ (by linarith only [h])
    rw [← heq] at hl
    linarith only [he, hl]
  · intro x y hx hy hd
    have h1 := (q.cover x hx).1
    have h2 := (q.cover y hy).1
    rw [dist_comm] at h1
    have h := near _ _ _ (q.low (q.pick x)) hx hy (by linarith only [h1]) hd
    have h' := near _ _ _ (q.low (q.pick x)) hy (q.low (q.pick y)) h (by linarith only [h2])
    exact q.sep _ _ (by linarith only [h'])

end FiniteClusters
