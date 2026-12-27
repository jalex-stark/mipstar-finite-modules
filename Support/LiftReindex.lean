import Support.Sec7.FromCertificate
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Transport both sides of internality along a different basis indexing at
each coordinate. The trace computation follows ReseatMatrix. -/
noncomputable section
namespace AuxLift
open Filter Topology Finset Sec7 Sec7.Geometry

variable {N : Type} [Fintype N] [DecidableEq N]
local notation "M" => Matrix N N ℂ

def move (N : Type) [Fintype N] [DecidableEq N] :
    Matrix N N ℂ →⋆ₐ[ℂ] Matrix (Fin (Fintype.card N)) (Fin (Fintype.card N)) ℂ :=
  { (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin N)).toAlgHom with
    map_star' := fun _ => rfl }

lemma onto (N : Type) [Fintype N] [DecidableEq N] : Function.Surjective (move N) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin N)).surjective

lemma trace (x : M) : (move N x).trace = x.trace :=
  Equiv.sum_comp (Fintype.equivFin N).symm (fun i => x i i)

lemma moved (x : M) :
    (matrixTrace (Fin (Fintype.card N))).Q (move N x) = (matrixTrace N).Q x := by
  unfold Tr.Q
  rw [← map_star,← map_mul]
  change (move N (star x*x)).trace.re / (Fintype.card (Fin (Fintype.card N)):ℝ) =
    (star x*x).trace.re / (Fintype.card N:ℝ)
  rw [trace,Fintype.card_fin]

lemma move_un {x : M} (h : Un x) : Un (move N x) :=
  ⟨by rw [← map_star,← map_mul,h.left,map_one],by rw [← map_star,← map_mul,h.right,map_one]⟩

lemma move_ball {x : M} (h : Ball x) : Ball (move N x) := by
  intro y
  obtain ⟨z,rfl⟩ := onto N y
  rw [← map_mul,moved,moved]
  exact h z

variable {S : Type}

lemma move_word (g : S → M) (w : List S) :
    word (fun s => move N (g s)) w = move N (word g w) := by
  induction w with
  | nil => rw [nil_word,nil_word,map_one]
  | cons s w ih => rw [cons_word,cons_word,ih,map_mul]

variable [Fintype S]

lemma move_cost (g : S → M) (x : M) :
    cost (matrixTrace (Fin (Fintype.card N))) (fun s => move N (g s)) (move N x) =
    cost (matrixTrace N) g x := by
  simp only [cost,bracket,← map_mul,← map_sub,moved]

variable {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (g : ∀ i, S → Matrix (n i) (n i) ℂ)
  {f : Filter ℕ}

theorem pullback (A : ∀ i, StarSubalgebra ℂ
      (Matrix (Fin (Fintype.card (n i))) (Fin (Fintype.card (n i))) ℂ))
    (lift : Lifts f A (fun i j => move (n i) (g i j)))
    (central : CentralInLimit A (fun i j => move (n i) (g i j)) f) :
    let B := fun i => (A i).comap (move (n i))
    Lifts f B g ∧ CentralInLimit B g f := by
  intro B
  constructor
  · intro x hx small
    obtain ⟨w,hw,hxw⟩ := lift (fun i => move _ (x i)) (fun i => move_ball (hx i))
      (by simpa only [move_cost] using small)
    choose y hy using fun i => onto (n i) (w i)
    refine ⟨y,fun i => ?_,?_⟩
    · change move (n i) (y i) ∈ A i
      rw [hy]; exact hw i
    · simp only [← hy,← map_sub,moved] at hxw
      exact hxw
  · intro v hv
    simpa only [move_cost] using central (fun i => move _ (v i))
      (fun i => ⟨(hv i).1,move_un (hv i).2⟩)

end AuxLift
