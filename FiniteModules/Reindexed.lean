import FiniteModules.Published
import Support.LiftReindex

/-! Transfer the full representative statement of matrix internality.
The gap, both directions of membership, and the uniform multiplier
bound must all use the same ultrafilter. -/
noncomputable section
namespace FiniteModules.Internal
open Filter Topology Sec7 Sec7.Geometry AuxLift
open Published (Mat)

def Multiplier {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (x : ∀ i, Mat (n i)) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i y, (matrixTrace (n i)).Q (x i * y) ≤ K * (matrixTrace (n i)).Q y

def Standard : Prop :=
  ∀ (L : Ultrafilter ℕ), (L : Filter ℕ) ≤ atTop →
  ∀ (d : ℕ → ℕ) [∀ i, NeZero (d i)] (S : Type) [Fintype S] [Nonempty S]
    (g : ∀ i, S → Mat (Fin (d i))), (∀ i s, Un (g i s)) →
    ∀ C : ℝ, 0 ≤ C → LimitGap (L : Filter ℕ) g C →
    ∃ B : ∀ i, StarSubalgebra ℂ (Mat (Fin (d i))),
      ∀ x : ∀ i, Mat (Fin (d i)), (∀ i, Ball (x i)) →
      (Tendsto (fun i => cost (matrixTrace (Fin (d i))) (g i) (x i)) (L : Filter ℕ) (𝓝 0) ↔
        ∃ w : ∀ i, Mat (Fin (d i)), (∀ i, w i ∈ B i) ∧ Multiplier w ∧
          Tendsto (fun i => (matrixTrace (Fin (d i))).Q (x i - w i)) (L : Filter ℕ) (𝓝 0))

variable {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Type} [Fintype S] {g : ∀ i, S → Mat (n i)} {f : Filter ℕ}

lemma move_multiplier (x : ∀ i, Mat (n i)) :
    Multiplier (fun i => move (n i) (x i)) ↔ Multiplier x := by
  constructor
  · rintro ⟨K,p,h⟩
    refine ⟨K,p,fun i y => ?_⟩
    simpa only [← map_mul,moved] using h i (move (n i) y)
  · rintro ⟨K,p,h⟩
    refine ⟨K,p,fun i y => ?_⟩
    obtain ⟨z,rfl⟩ := onto (n i) y
    rw [← map_mul,moved,moved]
    exact h i z

lemma move_gap {C : ℝ} (h : LimitGap f g C) :
    LimitGap f (fun i s => move (n i) (g i s)) C := by
  intro x hx
  choose a ha using fun i => onto (n i) (x i)
  have hb (i) : Ball (a i) := by
    intro y
    have e := hx i (move (n i) y)
    rw [← ha,← map_mul,moved,moved] at e
    exact e
  obtain ⟨b,hb,comm,close⟩ := h a hb
  refine ⟨fun i => move (n i) (b i),fun i => move_ball (hb i),?_,?_⟩
  · simpa only [move_cost] using comm
  · simpa only [← ha,← map_sub,moved,move_cost] using close

theorem of_standard (proof : Standard) : Published.ALT := by
  intro L hL n fn dn nn S fs ns g hg gap
  obtain ⟨C,hC,limit⟩ := gap
  let d i := Fintype.card (n i)
  letI : ∀ i, NeZero (d i) := fun _ => ⟨Fintype.card_pos.ne'⟩
  let u := fun i j => move (n i) (g i j)
  have hu (i j) : Un (g i j) := ⟨(hg i j).1,(hg i j).2⟩
  have step : LimitGap (L : Filter ℕ) g C := limit
  obtain ⟨B,valid⟩ := proof L hL d S u (fun i j => move_un (hu i j)) C hC (move_gap step)
  refine ⟨fun i => (B i).comap (move (n i)),fun x hx => ?_⟩
  have H := valid (fun i => move (n i) (x i)) (fun i => move_ball (hx i))
  simp only [u,d,move_cost] at H
  constructor
  · intro hc
    obtain ⟨v,hv,k,lim⟩ := H.mp hc
    choose w hw using fun i => onto (n i) (v i)
    refine ⟨w,?_,(move_multiplier w).mp ?_,?_⟩
    · intro i
      change move (n i) (w i) ∈ B i
      rw [hw]
      exact hv i
    · simp only [hw]
      exact k
    · simp only [← hw,← map_sub,moved] at lim
      exact lim
  · rintro ⟨w,hw,k,lim⟩
    apply H.mpr
    refine ⟨fun i => move (n i) (w i),hw,(move_multiplier w).mpr k,?_⟩
    simp only [← map_sub,moved]
    exact lim

end FiniteModules.Internal
