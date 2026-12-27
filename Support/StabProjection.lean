import Support.StabTransport
import Support.ImproveBounds
import Support.TailPaths

/-! Assemble the stabilizer correction and label transport on the pieces
of Section 7. All input group identities are in the fixed presentation. -/
noncomputable section
open Finset Filter Topology Sec7 Sec5 Sec5.Tables Sec5.Selected Sec4.Characters
open Sec7.BinTransport (push permutations)
namespace Stabilizer

variable {G C B D J ι : Type} {Λ : Type*} {m : ℕ}
    (R : Rules (Vec m) C B D (G ⊕ G)) (rel : Λ → List (G ⊕ G))

def column (col : G → Fin m) : G ⊕ G → Fin m := Sum.elim col col

/-- Purely algebraic data. The last two fields are precisely the transport
and hyperplane-stabilizer computations in the group presentation.
No estimate or permutation model occurs in these hypotheses. -/
structure Orbit where
  path : Vec m → List C
  reaches : ∀ v, v ≠ 0 → target R (path v) = v
  col : G → Fin m
  fixed : ∀ b, R.first (column col (R.stab b)) = 0
  linear : ∀ t, ∃ σ : Vec m ≃+ Vec m, ∀ v, R.action t v = σ v
  letters : ∀ i j, i ≠ j → ∃ t, R.action t = RankTail.transv i j
  constant : ∀ t v, v ≠ 0 → Related rel (subgen R)
    (Decompose.signed G (R.constant t) * word R (path v))
    (word R (path (R.action t v)))
  shear : ∀ s (v : Vec m), v (column col s) = 0 → v ≠ 0 →
    Related rel (subgen R) (Decompose.signed G s * word R (path v))
      (word R (path v))

variable [Fintype C] [Fintype G] [Fintype B] [Nonempty B] [Fintype Λ]
    [Fintype J] {κ : ℝ} {z : J → MonoidAlgebra ℝ
      (PresentedGroup (Prepared.presentation rel))}
    {f : Filter ι} (Q : ι → Sample G)

/-- A common vanishing error controls the projection and all the directional
tail estimates. The metric bound uses M=4/(1-√(1-κ))² against the largest
stabilizer bit error. Every path and proof length only affects other terms. -/
theorem projection (O : Orbit R rel) (hm : 1 ≤ m)
    (hz : Certificate.SOS (Prepared.presentation rel) (Certificate.lazyD (subgen R)) κ z)
    (hk : 0 < κ) (hk' : κ ≤ 1)
    (hrel : ∀ l, Tendsto (fun n => Selected.moved (Q n) rel l) f (𝓝 0)) :
    ∃ η : ι → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η f (𝓝 0) ∧
      ∀ n, Improve.Projection (chi (m:=m)) R (permutations (Q n).τ)
        (project R (Q n) O.path κ) (cost κ) (routeCost O.path) (η n) ∧
        ∃ K : RankTail.Coordinates (Q n) m, ∀ x,
          RankTail.Moves K (project R (Q n) O.path κ x) (m * η n) := by
  obtain ⟨δ,hd,hδ,e⟩ := rounding (subgen R) rel Q (Equiv.sumComm B B)
    (subgen_flip R) hz hk hk' hrel
  obtain ⟨L,hL,con⟩ := transport R O.path rel
    (fun k : C × Vec m => R.constant k.1) Prod.snd (fun k => R.action k.1 k.2)
    (fun _ => True) (by
      intro k _
      obtain ⟨σ,hσ⟩ := O.linear k.1
      dsimp only
      rw [hσ]
      exact ⟨fun h => by rw [h,map_zero], fun h => σ.injective (h.trans (map_zero σ).symm)⟩)
    (fun k _ => O.constant k.1 k.2)
  obtain ⟨L',hL',sh⟩ := transport R O.path rel
    (fun k : (G ⊕ G) × Vec m => k.1) Prod.snd Prod.snd
    (fun k => k.2 (column O.col k.1) = 0) (fun _ _ => Iff.rfl)
    (fun k h => O.shear k.1 k.2 h)
  let η := fun n => δ n + (L+L') * (aggregate (Q n) rel + δ n)
  have hzη : Tendsto η f (𝓝 0) := by
    simpa only [η,zero_add,mul_zero] using
      hδ.add (((aggregate_zero rel Q hrel).add hδ).const_mul (L+L'))
  have hδη (n) : δ n ≤ η n := le_add_of_nonneg_right
    (mul_nonneg (add_nonneg hL hL') (add_nonneg (aggregate_nn _ _) (hd n)))
  have hη (n) : 0 ≤ η n := (hd n).trans (hδη n)
  refine ⟨η,hη,hzη,?_⟩
  intro n
  let q := Q n
  let p := project R q O.path κ
  have cap (x : Table (Vec m) q.P) (k : ℝ) (h : k ≤ L+L') :
      k * (aggregate q rel + motion q (subgen R) (seed R q κ x)) ≤ η n := by
    have hm0 : 0 ≤ motion q (subgen R) (seed R q κ x) := by rw [motion_eq]; exact moved_nn _ _ _
    exact (mul_le_mul h (add_le_add le_rfl (seed_estimate R q (hd n) (e n) x).1)
      (add_nonneg (aggregate_nn _ _) hm0) (add_nonneg hL hL')).trans
        (le_add_of_nonneg_left (hd n))
  have ce (x : Table (Vec m) q.P) (t : C) (v : Vec m) :
      err q.P (push (permutations q.τ (R.constant t)) ((p x).bit v))
        ((p x).bit (R.action t v)) ≤ η n :=
    (con q (seed R q κ x) (t,v) trivial).trans (cap x L (le_add_of_nonneg_right hL'))
  have se (x : Table (Vec m) q.P) (s : G ⊕ G) (v : Vec m)
      (hv : v (column O.col s) = 0) :
      err q.P (push (permutations q.τ s) ((p x).bit v)) ((p x).bit v) ≤ η n :=
    (sh q (seed R q κ x) (s,v) hv).trans (cap x L' (le_add_of_nonneg_left hL))
  constructor
  · refine ⟨preserves_signed q.keeps,O.linear,project_zero R q O.path κ,?_,?_,ce,?_⟩
    · intro x d r h1 h2 h3 h4 h5
      exact (projection_cost R q O.path O.reaches κ (δ n) (hd n) (e n)
        x d r h1 h2 h3 h4 h5).trans (add_le_add le_rfl (hδη n))
    · intro x
      rw [project_at_zero,err_self]
      exact hη n
    · intro x b
      exact ⟨coord (column O.col (R.stab b)),(kernel _ _).mpr (O.fixed b),
        fun v hv => se x _ _ ((kernel _ _).mp hv)⟩
  · exact RankTail.of_rules R p hm (hη n) O.letters ce O.col
      (fun x s v hv => se x (.inl s) v hv)

end Stabilizer
