import LeanMipstar.ParRep.Setup

/-!
# Dependency-breaking variables (BVY, Section 3.2, lines 641–688)

* `DBVal`, `omegaOf`: the variable `Ω` of the definition at line 650. Coordinate `i ∉ C` carries
  `Ωᵢ = (Dᵢ, Mᵢ)` (`Sum.inl ω`), coordinate `i ∈ C` carries `(Xᵢ, Yᵢ)` (`Sum.inr (x, y)`).
  `R = (Ω, A_C, B_C)` is the pair `(omegaOf …, (a, b))` restricted to `C`; we state the
  facts below for the full answers `(a, b)`, from which those for `(A_C, B_C)` follow by summing.
* `lawOXY`, `coordLaw`, `lawOXY_eq_prod`, `coordLaw_condIndep`, `lawFull_eq`:
  `claim:ufacts` (line 664).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace MIPStar

namespace Game

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  (G : Game X Y A B) (α : ℝ) (x₀ : X) (y₀ : Y) {n : ℕ} (C : Finset (Fin n))

/-- The value space of one coordinate of the dependency-breaking variable `Ω` (line 650):
`Sum.inl ω` is `Ωᵢ = (Dᵢ, Mᵢ)` for `i ∉ C`, `Sum.inr (x, y)` is `(Xᵢ, Yᵢ)` for `i ∈ C`. -/
abbrev DBVal (X Y : Type*) := (X ⊕ Y) ⊕ (X × Y)

/-- BVY, definition at line 650: the realisation of `Ω` determined by `(D, M) = ω` and the
questions `(x, y)`. -/
def omegaOf (ω : Fin n → X ⊕ Y) (x : Fin n → X) (y : Fin n → Y) : Fin n → DBVal X Y :=
  fun i => if i ∈ C then Sum.inr (x i, y i) else Sum.inl (ω i)

/-- The law of `(Ω, X, Y, A, B)` under `P`. -/
noncomputable def lawFull (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (o : Fin n → DBVal X Y) (x : Fin n → X) (y : Fin n → Y) (a : Fin n → A) (b : Fin n → B) :
    ℝ :=
  ∑ ω, if omegaOf C ω x y = o then G.bigP α x₀ y₀ corr ω x y a b else 0

/-- The law of `(Ω, X, Y)` under `P`. -/
noncomputable def lawOXY (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (o : Fin n → DBVal X Y) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ a, ∑ b, G.lawFull α x₀ y₀ C corr o x y a b

/-- The single-coordinate law of `(Ωᵢ, Xᵢ, Yᵢ)` (`claim:ufacts`, item 1). -/
noncomputable def coordLaw (i : Fin n) : DBVal X Y → X → Y → ℝ
  | Sum.inl w, x, y => if i ∈ C then 0 else G.pHat α x₀ y₀ w x y
  | Sum.inr p, x, y => if i ∈ C ∧ p = (x, y) then G.μ x y else 0

theorem omegaOf_eq_iff (ω : Fin n → X ⊕ Y) (x : Fin n → X) (y : Fin n → Y)
    (o : Fin n → DBVal X Y) :
    omegaOf C ω x y = o ↔ ∀ i, omegaOf C ω x y i = o i := funext_iff

/-- The joint `∑ ω, [Ω = o] ∏ᵢ P̂` as a product over coordinates. -/
theorem sum_ite_prod (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (o : Fin n → DBVal X Y) (x : Fin n → X) (y : Fin n → Y) :
    (∑ ω, if omegaOf C ω x y = o then ∏ i, G.pHat α x₀ y₀ (ω i) (x i) (y i) else 0) =
      ∏ i, G.coordLaw α x₀ y₀ C i (o i) (x i) (y i) := by
  have h1 : ∀ ω : Fin n → X ⊕ Y,
      (if omegaOf C ω x y = o then ∏ i, G.pHat α x₀ y₀ (ω i) (x i) (y i) else 0) =
        ∏ i, (if omegaOf C ω x y i = o i then G.pHat α x₀ y₀ (ω i) (x i) (y i) else 0) := by
    intro ω
    by_cases h : omegaOf C ω x y = o
    · rw [if_pos h]; exact Finset.prod_congr rfl fun i _ => by rw [if_pos (congrFun h i)]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.1 ((omegaOf_eq_iff C ω x y o).not.1 h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  simp only [h1, omegaOf]
  rw [← Fintype.prod_sum (fun i w =>
    if (if i ∈ C then Sum.inr (x i, y i) else Sum.inl w) = o i then
      G.pHat α x₀ y₀ w (x i) (y i) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C
  · simp only [hi, if_true]
    rcases hoi : o i with w | p
    · simp [coordLaw, hi]
    · simp only [coordLaw, hi, true_and, Sum.inr.injEq]
      by_cases hp : (x i, y i) = p
      · rw [if_pos hp.symm]; simp only [hp, if_true]
        exact hG.pHat_marginal hα0 hα1 (x i) (y i)
      · rw [if_neg (Ne.symm hp)]; simp [hp]
  · simp only [hi, if_false]
    rcases hoi : o i with w | p
    · simp only [coordLaw, hi, if_false, Sum.inl.injEq]
      rw [Finset.sum_ite_eq' Finset.univ w]; simp
    · simp [coordLaw, hi]

/-- `P(Ω = o, x, y, a, b)` factors as `(∑ ω, [Ω = o] ∏ᵢ P̂) · corr`. -/
theorem lawFull_eq_mul (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (o : Fin n → DBVal X Y) (x : Fin n → X) (y : Fin n → Y) (a : Fin n → A) (b : Fin n → B) :
    G.lawFull α x₀ y₀ C corr o x y a b =
      (∑ ω, if omegaOf C ω x y = o then ∏ i, G.pHat α x₀ y₀ (ω i) (x i) (y i) else 0) *
        corr x y a b := by
  simp only [lawFull, bigP, Finset.sum_mul, ite_mul, zero_mul]

/-- BVY, `claim:ufacts`, item 2 (line 671), in the form
`P(Ω, X, Y, A, B) = P(Ω, X, Y) · P(A, B | X, Y)`: given the questions, the answers are
independent of `Ω`, the conditional law of the answers being `corr` (`claim:abxy`). Requires
the correlation to be normalised. -/
theorem lawFull_eq (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (hcorr : ∀ x y, ∑ a, ∑ b, corr x y a b = 1)
    (o : Fin n → DBVal X Y) (x : Fin n → X) (y : Fin n → Y) (a : Fin n → A) (b : Fin n → B) :
    G.lawFull α x₀ y₀ C corr o x y a b = G.lawOXY α x₀ y₀ C corr o x y * corr x y a b := by
  simp only [lawOXY, lawFull_eq_mul, ← Finset.mul_sum, hcorr, mul_one]

/-- BVY, `claim:ufacts`, item 1, first part (line 666): the law of `(X, Y, Ω)` is a product
over the `n` coordinates, the factor of coordinate `i` being `coordLaw i`. -/
theorem lawOXY_eq_prod (hG : G.IsAnchored α x₀ y₀) (hα0 : 0 < α) (hα1 : α < 1)
    (corr : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (hcorr : ∀ x y, ∑ a, ∑ b, corr x y a b = 1)
    (o : Fin n → DBVal X Y) (x : Fin n → X) (y : Fin n → Y) :
    G.lawOXY α x₀ y₀ C corr o x y = ∏ i, G.coordLaw α x₀ y₀ C i (o i) (x i) (y i) := by
  rw [← G.sum_ite_prod α x₀ y₀ C hG hα0 hα1]
  simp only [lawOXY, lawFull_eq_mul, ← Finset.mul_sum, hcorr, mul_one]

/-- BVY, `claim:ufacts`, item 1, second part (line 667): in every coordinate, `Xᵢ` and `Yᵢ` are
independent given `Ωᵢ`, in the division-free form
`P(o, x, y) P(o) = P(o, x) P(o, y)`. For `i ∉ C` this is `clm:dependency-breaking-1` and needs
the conditionals `P̂_{X|DM}`, `P̂_{Y|DM}` at `o` to be normalised; for `i ∈ C` it is automatic. -/
theorem coordLaw_condIndep (i : Fin n) (o : DBVal X Y)
    (hX : ∀ w, o = Sum.inl w → ∑ x, G.pXgivenDM α x₀ w x = 1)
    (hY : ∀ w, o = Sum.inl w → ∑ y, G.pYgivenDM α y₀ w y = 1) (x : X) (y : Y) :
    G.coordLaw α x₀ y₀ C i o x y * (∑ x', ∑ y', G.coordLaw α x₀ y₀ C i o x' y') =
      (∑ y', G.coordLaw α x₀ y₀ C i o x y') * (∑ x', G.coordLaw α x₀ y₀ C i o x' y) := by
  rcases o with w | ⟨p, q⟩
  · by_cases hi : i ∈ C
    · simp [coordLaw, hi]
    · simp only [coordLaw, hi, if_false]
      exact G.pHat_condIndep α x₀ y₀ w (hX w rfl) (hY w rfl) x y
  · by_cases hi : i ∈ C
    · simp only [coordLaw, hi, true_and, Prod.mk.injEq]
      simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases hx : p = x <;> by_cases hy : q = y <;> simp [hx, hy]
    · simp [coordLaw, hi]

end Game

end MIPStar
