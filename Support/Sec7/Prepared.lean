import Support.Sec7.Decompose
import Support.Sec7.Cells
import Support.Sec7.Grouping
import Support.Sec7.Paste

/-! From the common log grid and one quotient identity to completed permutations
on the original atoms, with expansion and excluded mass on the same pieces. -/
noncomputable section
open Finset
namespace Sec7.Prepared
open BinTransport Decompose Cells Across
universe v
variable {α : Type v} {S Λ J A : Type*} [Fintype S] [Nonempty S] [Fintype Λ]
    [Fintype J] [Fintype α] [DecidableEq α] [Ring A] [StarRing A]

def presentation (rel : Λ → List (S ⊕ S)) := Set.range (fun l => raw (rel l))

def relCost (t : Tr A) (u : S → A) (rel : Λ → List (S ⊕ S)) (d r : ℝ) :=
  ∑ l, Real.exp d * (((rel l).length:ℝ)^2 * (4*r) + 4 * t.Q (word (letters u) (rel l) - 1))

def Ready (E : Resolution α A) (t : Tr A) (u : S → A) (d b r h ξ : ℝ) : Prop :=
  ∃ (L : Type v) (_ : Fintype L) (_ : DecidableEq L) (piece : α → L)
    (bad : Finset L) (τ : S → Equiv.Perm α),
    TestBridge.Completed E t piece (letters u) (permutations τ) (4 * (r + Real.exp d * b)) ∧
    (∀ a c, piece a = piece c → t.τ (E.p a) ≤ Real.exp d * t.τ (E.p c)) ∧
    (∑ i ∈ bad, t.τ ((Grouping.pieces E piece).p i)) ≤ Real.exp d * b / ξ ∧
    ∀ i, i ∉ bad → (Counting.fiber piece i).Nonempty → ∀ Y ⊆ Counting.fiber piece i,
      (h / 2) * (min Y.card ((Counting.fiber piece i) \ Y).card : ℕ) /
          (Counting.fiber piece i).card - ξ ≤
        (∑ s, Complete.displacement (τ s) Y) / (Counting.fiber piece i).card

omit [Fintype S] [Nonempty S] [Fintype α] [DecidableEq α] in
theorem glue_signed {I : Type*} {X : I → Type*} (e : α ≃ Σ i, X i)
    (τ : ∀ i, S → Equiv.Perm (X i)) :
    permutations (glue e τ) = glue e (fun i => permutations (τ i)) := by
  funext s
  cases s with
  | inl g => rfl
  | inr g =>
    ext a
    obtain ⟨⟨i,x⟩, rfl⟩ := e.symm.surjective a
    apply (glue e τ g).injective
    change glue e τ g ((glue e τ g).symm _) = _
    rw [Equiv.apply_symm_apply, glue_apply, glue_apply]
    simp [permutations]

theorem assemble (rel : Λ → List (S ⊕ S))
    {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup (presentation rel))}
    (hz : Certificate.SOS (presentation rel) (Certificate.lazyD (Decompose.signed S)) κ z)
    (hk : 0 < κ) (hk' : κ ≤ 1) (K : ℕ) (ξ : ℝ) (hξ : 0 < ξ)
    (E : Resolution α A) (t : Tr A) (hone : t.τ 1 = 1) (hpos : ∀ a, 0 < E.mass t a)
    (u : S → A) (hu : ∀ s, Un (u s)) (d r shift : ℝ) (hd : 0 < d)
    (σ : S → Equiv.Perm α) (hr : Realization E t u d r shift σ) :
    Ready E t u d (coeff (presentation rel) κ z K * relCost t u rel d r + tailCost S κ K)
      r (expansionRate S κ) ξ := by
  let c := Bins.grid (E.mass t) d shift
  let e := splitBins c
  let ψ := Cells.restrict c σ hr.bins
  let π := fun i => FreeGroup.lift (ψ i)
  let m := cellMass c (E.mass t)
  let w := fun i (x : Fiber c i) => E.mass t (e.symm ⟨i,x⟩)
  let B := coeff (presentation rel) κ z K * relCost t u rel d r + tailCost S κ K
  obtain ⟨_,hm,ht,hw,_,hrel⟩ := weighted_inputs σ rel E t u d r shift hone hr
  have hdcp : Result π w m (Real.exp d) (expansionRate S κ) B ξ :=
    decompose π hz hk hk' K (fun i => Cells.error (ψ i) rel)
      (fun i => error_bounds (ψ i) rel) w m _ _ _ hm ht (Real.exp_pos d).le hw hξ hrel
  have hgen : (fun i => generators (π i)) = ψ := by
    funext i s
    exact FreeGroup.lift_apply_of
  have hg : glue e ψ = σ := funext (glue_restrict c σ hr.bins)
  unfold Result at hdcp
  simp only [show ∀ i, generators (π i) = ψ i from congrFun hgen] at hdcp
  obtain ⟨P,bad,τ,hP,sub,keep,_,hedit,hmass,hex⟩ := hdcp
  have hi := glue_inside e P hP ψ τ (fun i Y hy s => keep i Y hy (.inl s))
  refine ⟨_,inferInstance,inferInstance,label e P,univ.sigma bad,glue e τ,?_,?_,?_,?_⟩
  · apply Across.completed E t _ u hu σ _ d r shift _ hr hi
    rw [← hg, glue_signed, glue_signed, glue_mass]
    exact hedit
  · apply Grouping.piece_ratio E _ t hpos d shift hd
    intro a b hab
    exact congrArg (fun i : Index c => i.val) (congrArg Sigma.fst hab)
  · simp only [Grouping.mass_sum, Counting.fiber]
    rw [bad_mass e (E.mass t) P bad hP sub]
    exact hmass
  · exact Paste.expansion e P bad hP τ _ ξ (fun i Y hy hy' => (hex i Y hy hy').2)

end Sec7.Prepared
