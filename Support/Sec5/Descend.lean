import Support.Sec5.Net
import Support.Sec5.Presentation

/-! Recover exact finite actions using only fixed-length relations in the limit. -/
noncomputable section
open Filter Topology
namespace Sec5
variable {ι : Type*} {S Λ : Type} {A : ι → Type} [∀ i, PseudoMetricSpace (A i)]
  {f : Filter ι} {D : ∀ i, A i → ℝ} {δ γ : ℝ}
  {o : ∀ i, A i} {T : ∀ i, S → A i → A i} {rel : Λ → List S × Option (List S)}

/-- Fixed operations preserve zero and act on the exact families in the limit. -/
structure LimitAction (f : Filter ι) (D : ∀ i, A i → ℝ)
    (o : ∀ i, A i) (T : ∀ i, S → A i → A i) (rel : Λ → List S × Option (List S)) : Prop where
  zero : ∀ i, D i (o i) = 0
  fixed : ∀ i s, T i s (o i) = o i
  stable : ∀ s x, Good f D x → Good f D (fun i => T i s (x i))
  congr : ∀ s x y, Near f x y → Near f (fun i => T i s (x i)) (fun i => T i s (y i))
  law : ∀ l x, Good f D x → Near f (fun i => eval (T i) (rel l).1 (x i))
    (fun i => rhs (T i) (o i) (rel l).2 (x i))

abbrev Point (q : ∀ i, Net (D i) δ γ) (i : ι) := ↥(q i).points

def rounded (q : ∀ i, Net (D i) δ γ) (T : ∀ i, S → A i → A i)
    (i : ι) (s : S) (x : Point q i) : Point q i := (q i).pick (T i s x)

def base (q : ∀ i, Net (D i) δ γ) (o : ∀ i, A i) (i : ι) : Point q i := (q i).pick (o i)

namespace Repair
variable (h : Repair f D δ γ) (q : ∀ i, Net (D i) δ γ) (a : LimitAction f D o T rel)

include h in
theorem agree (x y : ∀ i, Point q i) (hh : Near f (fun i => (x i).val) (fun i => (y i).val)) :
    ∀ᶠ i in f, x i = y i :=
  (hh.lt (half_pos h.gap)).mono fun i hi => (q i).sep _ _ hi

include h a in
theorem base_near : Near f o (fun i => (base q o i).val) := by
  apply (h.rounds q o _).2
  simp only [Good,a.zero]
  exact tendsto_const_nhds

include h a in
theorem eval_near (v : List S) (x : ∀ i, Point q i) :
    Near f (fun i => eval (T i) v (x i)) (fun i => (eval (rounded q T i) v (x i)).val) := by
  induction v with
  | nil =>
    simp only [Near, eval, List.foldr_nil, dist_self]
    exact tendsto_const_nhds
  | cons s w ih =>
    let y := fun i => eval (rounded q T i) w (x i)
    have hy := a.stable s _ (h.reps q y)
    exact (a.congr s _ _ ih).trans (h.rounds q _ hy).2

include h a in
theorem rhs_near (v : Option (List S)) (x : ∀ i, Point q i) :
    Near f (fun i => rhs (T i) (o i) v (x i))
      (fun i => (rhs (rounded q T i) (base q o i) v (x i)).val) := by
  cases v with
  | none => exact h.base_near q a
  | some w => exact h.eval_near q a w x

include h a in
theorem exact_law (l : Λ) : ∀ᶠ i in f, ∀ x,
    eval (rounded q T i) (rel l).1 x =
      rhs (rounded q T i) (base q o i) (rel l).2 x := by
  apply uniform (base q o)
  intro x
  refine h.agree q (fun i => eval (rounded q T i) (rel l).1 (x i))
    (fun i => rhs (rounded q T i) (base q o i) (rel l).2 (x i)) ?_
  exact ((h.eval_near q a (rel l).1 x).symm.trans
    (a.law l _ (h.reps q x))).trans (h.rhs_near q a (rel l).2 x)

include h a in
/-- The defining relations hold exactly on the finite nets on one large set. -/
theorem descend [Finite S] [Finite Λ] :
    ∀ᶠ i in f, Satisfies (rounded q T i) (base q o i) rel := by
  have hz (s : S) : ∀ᶠ i in f, rounded q T i s (base q o i) = base q o i := by
    apply h.agree q (fun i => rounded q T i s (base q o i)) (base q o)
    have ht := a.congr s _ _ (h.base_near q a).symm
    simp only [a.fixed] at ht
    exact ((h.rounds q _ (a.stable s _ (h.reps q (base q o)))).2.symm.trans ht).trans
      (h.base_near q a)
  filter_upwards [eventually_all.mpr hz, eventually_all.mpr (h.exact_law q a)]
    with i hi hj
  exact ⟨hi,hj⟩

end Repair
end Sec5
