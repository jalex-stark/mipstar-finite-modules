/- External statements. See AUDIT.md for the local sources and conventions. -/
import LeanMipstar.Statement

/-! General statements only. No test, presentation of the clock, or conclusion of
the proposed reduction is an external input. We work in the small universe. -/

noncomputable section
namespace FiniteModules.Published

open Filter Topology
open scoped InnerProductSpace

section Internal
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev Mat (n : Type) := Matrix n n ℂ

def sq (x : Mat n) : ℝ := (star x * x).trace.re / (Fintype.card n : ℝ)

def contractive (x : Mat n) : Prop := ∀ y, sq (x * y) ≤ sq y

def energy {I : Type} [Fintype I] (g : I → Mat n) (x : Mat n) : ℝ :=
  ∑ j, sq (x * g j - g j * x)

end Internal

/-- Alekseev, Liu and Thom, arXiv:2609.37761, Theorem B.
Matrix-ultraproduct formulation on exact unitary lifts. The distance estimate is on representatives
modulo the trace ideal. The equivalence asserts internality of the *whole* relative
commutant on the unit ball. The lifts on the right need only be uniformly bounded. -/
def ALT : Prop :=
  ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
  ∀ (n : ℕ → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (I : Type) [Fintype I] [Nonempty I] (g : ∀ i, I → Mat (n i)),
    (∀ i j, g i j ∈ Matrix.unitaryGroup (n i) ℂ) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ∀ i, Mat (n i), (∀ i, contractive (x i)) →
      ∃ y : ∀ i, Mat (n i), (∀ i, contractive (y i)) ∧
        Tendsto (fun i => energy (g i) (y i)) (U : Filter ℕ) (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ℕ),
          sq (x i - y i) ≤ ε + C * energy (g i) (x i)) →
    ∃ A : ∀ i, StarSubalgebra ℂ (Mat (n i)),
      ∀ x : ∀ i, Mat (n i), (∀ i, contractive (x i)) →
      (Tendsto (fun i => energy (g i) (x i)) (U : Filter ℕ) (𝓝 0) ↔
       ∃ w : ∀ i, Mat (n i), (∀ i, w i ∈ A i) ∧
         (∃ K : ℝ, 0 ≤ K ∧ ∀ i y, sq (w i * y) ≤ K * sq y) ∧
         Tendsto (fun i => sq (x i - w i)) (U : Filter ℕ) (𝓝 0))

section Representations

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]

def orthogonal (ρ : G →* Module.End ℝ V) : Prop :=
  ∀ g x, ‖ρ g x‖ = ‖x‖

def offFixed (ρ : G →* Module.End ℝ V) (x : V) : Prop :=
  ∀ y, (∀ g, ρ g y = y) → ⟪x, y⟫_ℝ = 0

def inverseBound (S : Set G) (B : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : G →* Module.End ℝ E), orthogonal ρ →
    ∀ x, offFixed ρ x → ∀ ε : ℝ, 0 ≤ ε → (∀ s ∈ S, ‖ρ s x - x‖ ≤ ε) → ‖x‖ ≤ B * ε

def gap (S : Finset G) (δ : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : G →* Module.End ℝ E), orthogonal ρ →
    ∀ x, offFixed ρ x → 2 * δ * ‖x‖ ^ 2 ≤ ∑ s ∈ S, ‖ρ s x - x‖ ^ 2

def laplacian (S : Finset G) : MonoidAlgebra ℝ G :=
  ∑ s ∈ S, (1 - MonoidAlgebra.single s (1 : ℝ))

def adj (x : MonoidAlgebra ℝ G) : MonoidAlgebra ℝ G :=
  MonoidAlgebra.mapDomain (fun g : G => g⁻¹) x

/-- The normalized Laplacian for a rational probability measure on S. -/
def delta (S : Finset G) (μ : G → ℚ) : MonoidAlgebra ℝ G :=
  ∑ g ∈ S, (μ g : ℝ) • (1 - MonoidAlgebra.single g (1 : ℝ))

/-- The spectral lower bound for the normalized operator on the complement
of its kernel, expressed on every real orthogonal representation. -/
def measuredGap (S : Finset G) (μ : G → ℚ) (δ : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : G →* Module.End ℝ E), orthogonal ρ →
    ∀ x, offFixed ρ x → 2 * δ * ‖x‖ ^ 2 ≤ ∑ s ∈ S, (μ s : ℝ) * ‖ρ s x - x‖ ^ 2

def rationalImage (x : MonoidAlgebra ℚ G) : MonoidAlgebra ℝ G :=
  Finsupp.mapRange (fun a : ℚ => (a : ℝ)) (by simp) x

/-- Ozawa, arXiv:1312.5431, Main Theorem, p. 2, rational strict-gap clause.
The spectral hypothesis supplies property (T) by the criterion on p. 1.
The rational certificate is compared after inclusion in the real algebra. -/
def Ozawa : Prop :=
  ∀ (Γ : Type) [Group Γ] (S : Finset Γ) (μ : Γ → ℚ),
    (∀ g ∈ S, 0 < μ g) → (∀ g ∉ S, μ g = 0) →
    (∀ g ∈ S, g⁻¹ ∈ S ∧ μ g⁻¹ = μ g) → (∑ g ∈ S, μ g) = 1 →
    Subgroup.closure (S : Set Γ) = ⊤ →
    ∀ κ : ℚ, 0 < κ → ∀ δ : ℝ, (κ : ℝ) < δ → measuredGap S μ δ →
      ∃ (r : ℕ) (c : Fin r → ℚ) (z : Fin r → MonoidAlgebra ℚ Γ), (∀ j, 0 < c j) ∧
        delta S μ * delta S μ - (κ : ℝ) • delta S μ =
          ∑ j, (c j : ℝ) • (adj (rationalImage (z j)) * rationalImage (z j))

end Representations

section Steinberg

abbrev Off (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}

variable {m : ℕ} {R : Type} [Ring R]

def root (i j : Fin m) (r : R) : FreeGroup (Off m × R) :=
  if h : i ≠ j then FreeGroup.of (⟨(i,j), h⟩, r) else 1

/-- The chain convention is xy = zyx, where z has coefficient rs. -/
def steinbergRelations (m : ℕ) (R : Type) [Ring R] : Set (FreeGroup (Off m × R)) :=
  {w |
    (∃ (i j : Fin m) (r s : R), i ≠ j ∧
      w = root i j (r+s) * (root i j r * root i j s)⁻¹) ∨
    (∃ (i j k l : Fin m) (r s : R), i ≠ j ∧ k ≠ l ∧ i ≠ l ∧ j ≠ k ∧
      w = root i j r * root k l s * (root k l s * root i j r)⁻¹) ∨
    (∃ (i j k : Fin m) (r s : R), i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      w = root i j r * root j k s * (root i k (r*s) * (root j k s * root i j r))⁻¹)}

abbrev St (m : ℕ) (R : Type) [Ring R] := PresentedGroup (steinbergRelations m R)

def generators (m : ℕ) {d : ℕ} (s : Fin d → R) : Set (St m R) :=
  {g | ∃ (i j : Fin m) (r : R), i ≠ j ∧
       (r = 1 ∨ ∃ t, r = s t) ∧
       g = PresentedGroup.mk (steinbergRelations m R) (root i j r)}

def ringFP (R : Type) [Ring R] : Prop :=
  ∃ (n k : ℕ) (a b : Fin k → FreeAlgebra ℤ (Fin n)),
    Nonempty (RingQuot (fun u v => ∃ t, u = a t ∧ v = b t) ≃+* R)

def groupFP (G : Type) [Group G] : Prop :=
  ∃ (n k : ℕ) (rel : Fin k → FreeGroup (Fin n)),
    Nonempty (PresentedGroup (Set.range rel) ≃* G)

/-- Krstić and McCool, Presenting GLₙ(k⟨T⟩), Theorem 3, as quoted in
Ershov and Jaikin-Zapirain, arXiv:0809.4095, p. 35 after Proposition 6.3. -/
def EJFinitePresentation : Prop :=
  ∀ (A : Type) [Ring A] [Nontrivial A], ringFP A →
    ∀ n : ℕ, 4 ≤ n → groupFP (St n A)

/-- Reciprocal of the lower bound in Theorem 6.2. See also Appendix A. -/
def ejDenominator (d n : ℕ) : ℝ :=
  8 * (12 * Real.sqrt (2 * d) + 2 * Real.sqrt (3 * n) + 36 * Real.sqrt 2)

/-- Polynomial envelope for downstream rank selection. -/
def B (d n : ℕ) : ℝ := 10000 * (1 + (d : ℝ) + n) ^ 2

/-- Ershov and Jaikin-Zapirain, arXiv:0809.4095, Theorem 6.2.
The inverse displacement form of the bound, on the generating set (6.3). -/
def EJPropertyT : Prop :=
  ∀ (A : Type) [Ring A] [Nontrivial A] (d : ℕ) (s : Fin d → A),
    Subring.closure (Set.range s) = ⊤ →
    ∀ n : ℕ, 3 ≤ n → inverseBound (generators n s) (ejDenominator d n)

end Steinberg
end FiniteModules.Published

namespace FiniteModules
open Published MIPStar
open Nat.Partrec (Code)

/-- Exact Stage A target. The program, presentations and all constants are internal. -/
def StageA : Prop :=
  ALT → EJPropertyT → EJFinitePresentation → Ozawa → MIPStar.HaltingReducesToQValueGap

/-- Audit by unfolding the actual host definition. This proves only equivalence of
statements. The reduction is proved separately. -/
theorem stageA_iff : StageA ↔
    (ALT → EJPropertyT → EJFinitePresentation → Ozawa →
      ∃ f : Code → CGame, Computable f ∧ ∀ c : Code,
        ((c.eval 0).Dom → (f c).qValue = 1) ∧
        (¬(c.eval 0).Dom → (f c).qValue ≤ 1 / 2)) :=
  Iff.rfl

end FiniteModules
