import Support.RootChart
import Support.SosWideRank

/-! Concrete charts live in actual groups. No quotient word proofs
or finite presentations occur in their input. -/
noncomputable section
namespace RootWindow
open Sec7 Filter RootSOS
open scoped Classical
variable {S Ω G I : Type} [Group G] [Fintype I]

structure WideChart (v : I → G) (B : ℝ) where
  A : Type
  K : Type
  [finiteA : Fintype A]
  [inh : Nonempty A]
  [field : Field K]
  [finiteK : Fintype K]
  x : A → K → G
  addition : ∀ i, Axis (x i)
  pairs : ∀ i j, i ≠ j → Compatible (x i) (x j)
  L : ℕ
  M : ℕ
  letters : ∀ i, Reaches (Function.uncurry x) L (v i)
  axes : ∀ j, Reaches v M (Function.uncurry x j)
  src : 4 * (Fintype.card A : ℝ) ≤ B
  dst : (Fintype.card I : ℝ) ≤ B
  left : (L : ℝ) ≤ B
  right : (M : ℝ) ≤ B
  large : 4 * (Fintype.card A)^2 ≤ Fintype.card K

attribute [instance] WideChart.finiteA WideChart.inh WideChart.field WideChart.finiteK

variable {r : Ω → List (S ⊕ S)} {f : FreeGroup S →* G} {u : I → FreeGroup S} {B : ℝ}

lemma WideChart.size {v : I → G} (c : WideChart v B) :
    (Fintype.card c.A - 1)^2 < Fintype.card c.K := by
  have h := Nat.pow_le_pow_left (Nat.sub_le (Fintype.card c.A) 1) 2
  have p : 0 < Fintype.card c.A ^ 2 := by positivity
  have q := c.large
  omega

theorem wide_chart (full : Full f r) (c : WideChart (f ∘ u) B) :
    ∀ᶠ s : Finset Ω in atTop, ∃ w : Witness (Prepared.presentation (part r s)) u,
      w.Wide B := by
  choose p hp using c.axes
  let y : c.A → c.K → FreeGroup S := fun i a => ((p (i,a)).map u).prod
  have e : (fun i => f ∘ y i) = c.x := by
    funext i a
    change f ((p (i,a)).map u).prod = _
    rw [map_list_prod,List.map_map]
    exact (hp (i,a)).2
  have e' : f ∘ Function.uncurry y = Function.uncurry c.x :=
    congrArg Function.uncurry e
  have ad := eventually_all.mpr fun i => axis (x:=y i) full
    (by rw [show f ∘ y i = c.x i from congrFun e i]; exact c.addition i)
  have pairs := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun h : i ≠ j => compatible (x:=y i) (y:=y j) full (by
      rw [show f ∘ y i = c.x i from congrFun e i,show f ∘ y j = c.x j from congrFun e j]
      exact c.pairs i j h)
  have letters := eventually_all.mpr fun i => reach (u:=Function.uncurry y)
    (v:=u i) (L:=c.L) full (by rw [e']; exact c.letters i)
  filter_upwards [ad,pairs,letters] with s a b l
  have axes (j : c.A × c.K) : Reaches (π r s ∘ u) c.M (π r s (Function.uncurry y j)) := by
    refine ⟨p j,(hp j).1,?_⟩
    change _ = π r s ((p j).map u).prod
    rw [map_list_prod,List.map_map]
  let w : Witness (Prepared.presentation (part r s)) u :=
    { A := c.A, K := c.K, x := fun i => π r s ∘ y i
      addition := a, pairs := b, size := c.size
      L := c.L, M := c.M, letters := l, axes := axes }
  exact ⟨w,c.src,c.dst,c.left,c.right,c.large⟩

end RootWindow
