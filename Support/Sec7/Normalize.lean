import Support.Sec7.Uniform
import Support.Sec7.BinTransport

/-! From the original fixed normalization tests to a common system
of weighted permutations. There is no sign-transport hypothesis. -/
noncomputable section
open Finset
namespace Sec7.Geometry
variable {n α S G : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype α] [Fintype S] [Fintype G]
  (B : StarSubalgebra ℂ (Matrix n n ℂ)) (E : Resolution α (Matrix n n ℂ))
  (g : S → Matrix n n ℂ)
local notation "M" => Matrix n n ℂ
local notation "Q" => Tr.Q (matrixTrace n)

omit [Nonempty n] in
lemma sign_inside (ha : Atoms B E) (b : α → Bool) : units B (E.sign b) := by
  refine ⟨?_,E.sign_unitary _⟩
  unfold Resolution.sign
  refine sum_mem fun a _ => ?_
  cases b a <;> simp only [Resolution.signedAtom, Bool.false_eq_true, ↓reduceIte]
  · exact neg_mem (ha.mem a)
  · exact ha.mem a

omit [Nonempty n] in
lemma sign_comm (ha : Atoms B E) (b : α → Bool) (w : M) (hw : w ∈ B) :
    w * E.sign b = E.sign b * w := by
  simp only [Resolution.sign, mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  cases b a <;> simp [Resolution.signedAtom, fixed_comm B (ha.central a) w hw]

omit [Nonempty n] in
lemma bracket_ad (u x y : M) (hu : Un u) :
    Q (bracket (u * x * star u) y) = Q (bracket (star u * y * u) x) := by
  rw [cost_swap (matrixTrace n) (star u * y * u) x,
    ← Q_ad hu (bracket x (star u * y * u))]
  simp only [bracket, mul_sub, sub_mul]
  have h1 : u * (x * (star u * y * u)) * star u = u * x * star u * y := by
    simp only [mul_assoc, hu.right, mul_one]
  have h2 : u * (star u * y * u * x) * star u = y * (u * x * star u) := by
    simp only [← mul_assoc, hu.right, one_mul]
  rw [h1, h2]

/-- Fixed normalization of a generator or its formal inverse. -/
def Normalizes (u : M) (l : ℕ) (ε : ℝ) : Prop :=
  ∀ s, ∃ w : List S, w.length ≤ l ∧ Q (star u * g s * u - word g w) ≤ ε

def normalCost (S : Type*) [Fintype S] (l : ℕ) (ε θ : ℝ) : ℝ :=
  Fintype.card S * (8*ε + 2 * (l:ℝ)^2 * θ)

omit [Nonempty n] in
theorem conjugate_cost (hg : ∀ s, Un (g s)) (u x : M) (hu : Un u) (hx : Un x)
    (l : ℕ) (ε θ : ℝ) (hn : Normalizes g u l ε)
    (init : cost (matrixTrace n) g x ≤ θ) :
    cost (matrixTrace n) g (u*x*star u) ≤ normalCost S l ε θ := by
  unfold cost normalCost
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun s _ => ?_
  obtain ⟨w,hl,he⟩ := hn s
  rw [bracket_ad u x _ hu]
  refine (move (matrixTrace n) _ (word g w) x hx).trans ?_
  rw [cost_swap (matrixTrace n) (word g w) x, mul_assoc (2:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul_of_nonneg_left ((telescope_le _ g hg x w l hl).trans
      (mul_le_mul_of_nonneg_left init (sq_nonneg _))) (by norm_num))

omit [Nonempty n] in
lemma conjugate_unitary (u x : M) (hu : Un u) (hx : Un x) :
    Un (u*x*star u) := (hu.mul hx).mul (un_star hu)

omit [Nonempty n] in
lemma sign_near (ha : Atoms B E) (C d θ : ℝ) (hC : 0 ≤ C)
    (app : Approximation B g d C)
    (u : M) (hu : Un u)
    (hb : ∀ x, units B x → cost (matrixTrace n) g (star u*x*u) ≤ θ)
    (b : α → Bool) (v : M) (hv : units B v) :
    Q (bracket v (u * E.sign b * star u)) ≤ 4 * (d + C*θ) := by
  rw [cost_swap, bracket_ad u _ _ hu]
  have hU : Un (star u * v * u) := ((un_star hu).mul hv.2).mul hu
  obtain ⟨w,hw,he⟩ := app (star u*v*u) (fun y => ((matrixTrace n).un_left hU y).le)
  have hq := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb v hv) hC))
  have eq : bracket (star u*v*u) (E.sign b) =
      (star u*v*u-w)*E.sign b - E.sign b*(star u*v*u-w) := by
    rw [bracket, sub_mul, mul_sub, sign_comm B E ha b w hw, sub_sub_sub_cancel_right]
  rw [eq]
  refine ((matrixTrace n).minus _ _).trans ?_
  rw [(matrixTrace n).un_right (E.sign_unitary b), (matrixTrace n).un_left (E.sign_unitary b)]
  linarith only [hq]

theorem sign_transport (ha : Atoms B E) (C d θ : ℝ) (hC : 0 ≤ C)
    (app : Approximation B g d C)
    (u : M) (hu : Un u)
    (hf : ∀ x, units B x → cost (matrixTrace n) g (u*x*star u) ≤ θ)
    (hb : ∀ x, units B x → cost (matrixTrace n) g (star u*x*u) ≤ θ)
    (b : α → Bool) :
    ∃ c, Q (u*E.sign b - E.sign c*u) ≤ 10 * (d + C*θ) := by
  let x := u * E.sign b * star u
  have hx : Un x := conjugate_unitary _ _ hu (E.sign_unitary _)
  have hself : star x = x := by
    simp only [x, star_mul, star_star, E.sign_star, mul_assoc]
  have hv := center_bound B E ha g d C app x
    (fun y => ((matrixTrace n).un_left hx y).le) _
    (sign_near B E g ha C d θ hC app u hu hb b)
  have hmass (a) : Q (E.p a * x) ≤ E.mass (matrixTrace n) a := by
    rw [(matrixTrace n).un_right hx]
    simp only [Tr.Q, (E.proj a).symm, (E.proj a).sq, Resolution.mass, le_refl]
  have hr := E.round_estimate (matrixTrace n) (matrixTrace_star n) ha.pos x hmass
  have hq : Q x = (matrixTrace n).τ 1 := by rw [Tr.Q, hx.left]
  rw [hq, hself, sub_self, sub_self, Tr.Q_zero] at hr
  let c := fun a => Resolution.positive (matrixTrace n) (E.p a) x
  refine ⟨c, ?_⟩
  have he : u * E.sign b - E.sign c * u = (x - E.sign c) * u := by
    rw [sub_mul, show x * u = u * E.sign b by
      unfold x; rw [mul_assoc, hu.left, mul_one]]
  rw [he, (matrixTrace n).un_right hu]
  have hi : cost (matrixTrace n) g x ≤ θ := hf _ (sign_inside B E ha b)
  unfold c
  linarith only [hr, hv, mul_le_mul_of_nonneg_left hi hC]

/-- A single binning and a single tuple of permutations work on every
sign simultaneously, including word and relator estimates. -/
theorem normalized_permutations [DecidableEq α] [Nonempty α] (ha : Atoms B E)
    (hg : ∀ s, Un (g s)) (u : G → M) (hu : ∀ i, Un (u i))
    (C θ ε : ℝ) (hC : 0 ≤ C) (init : ∀ x, units B x → cost (matrixTrace n) g x ≤ θ)
    (l : ℕ) (forward : ∀ i, Normalizes g (u i) l ε)
    (back : ∀ i, Normalizes g (star (u i)) l ε) (width : ℝ) (hw : 0 < width) :
    let e := fun _ : G => 10 * (slack B g C + C * normalCost S l ε θ)
    ∃ (shift : ℝ) (σ : G → Equiv.Perm α),
      BinTransport.Realization E (matrixTrace n) u width
        (BinTransport.budget e e width) shift σ := by
  have hf (i) (x) (hx : units B x) :=
    conjugate_cost g hg (u i) x (hu i) hx.2 l ε θ (forward i) (init x hx)
  have hb (i) (x) (hx : units B x) :
      cost (matrixTrace n) g (star (u i)*x*u i) ≤ normalCost S l ε θ := by
    simpa only [star_star] using
      conjugate_cost g hg _ x (un_star (hu i)) hx.2 l ε θ (back i) (init x hx)
  intro e
  refine BinTransport.transport E (matrixTrace n) u hu ha.pos e e width hw ?_ ?_
  · intro i b
    apply sign_transport B E g ha C _ (normalCost S l ε θ) hC
      (approximation_slack B g C hC) _ (un_star (hu i)) _ _ b
    · simpa only [star_star] using hb i
    · simpa only [star_star] using hf i
  · intro i
    exact sign_transport B E g ha C _ (normalCost S l ε θ) hC
      (approximation_slack B g C hC) _ (hu i) (hf i) (hb i)
end Sec7.Geometry
