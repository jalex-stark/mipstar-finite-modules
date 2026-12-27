import Support.Sec7.Signed
import Mathlib.Tactic.Abel

/-! From individual slot approximations to tests of bounded arity.
Both sides use the same choice of test instance on each piece.
The list order is the order of matrix multiplication. -/
noncomputable section
open Finset
namespace Sec7
variable {A ι J : Type*} [Ring A] [StarRing A] [Fintype ι]
    (P : Resolution ι A) (t : Tr A)

theorem Resolution.contract_left (u : ι → A) (hu : ∀ i, Un (u i)) (x : A) :
    t.Q (P.block u * x) ≤ t.Q x := by
  have eq : P.block u * x = ∑ i, P.p i * (u i * (P.p i * x)) := by
    simp only [Resolution.block, sum_mul, mul_assoc]
  rw [eq, P.Q_left, ← P.split t x]
  exact sum_le_sum fun i _ =>
    (t.proj_left (P.proj i) _).trans (t.un_left (hu i) _).le

theorem Resolution.contract_right (u : ι → A) (hu : ∀ i, Un (u i)) (x : A) :
    t.Q (x * P.block u) ≤ t.Q x := by
  have hs (i) : Un (star (u i)) :=
    ⟨by simpa using (hu i).right, by simpa using (hu i).left⟩
  rw [← t.Q_star, star_mul, P.block_star, ← t.Q_star x]
  exact P.contract_left t _ hs _

lemma Resolution.mul_first (u v : ι → A) (hv : ∀ i, Un (v i)) :
    t.Q (P.block u * P.block v - P.block (fun i => u i * v i)) ≤
      ∑ i, t.Q (bracket (P.p i) (u i)) := by
  have hs (i) : Un (star (v i)) :=
    ⟨by simpa using (hv i).right, by simpa using (hv i).left⟩
  rw [← t.Q_star, star_sub, star_mul, P.block_star, P.block_star, P.block_star]
  simp only [star_mul]
  refine (P.multiplicative t _ _ hs).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [← t.Q_star (bracket _ (u i))]
  simp only [bracket, star_sub, star_mul, (P.proj i).symm]
  exact (t.Q_sub_swap _ _).le

/-- One slot has one actual matrix for each test instance, and one
replacement for the whole assignment, e.g. an assembled sign. -/
structure Slot (J A : Type*) where
  actual : J → A
  rep : A

namespace Slot
variable (pick : ι → J)

structure Good (r : ℝ) (z : Slot J A) : Prop where
  un : ∀ j, Un (z.actual j)
  un_rep : Un z.rep
  approx : t.Q (z.rep - P.block (fun i => z.actual (pick i))) ≤ r
  leak : ∑ i, t.Q (bracket (P.p i) (z.actual (pick i))) ≤ r

def actualProd (zs : List (Slot J A)) (j : J) := (zs.map fun z => z.actual j).prod
def repProd (zs : List (Slot J A)) := (zs.map Slot.rep).prod

def loss : ℕ → ℝ
  | 0 => 0
  | n+1 => 4 * loss n + 6

lemma prod_un (zs : List (Slot J A)) (r : ℝ) (h : ∀ z ∈ zs, Good P t pick r z)
    (j : J) : Un (actualProd zs j) := by
  induction zs with
  | nil => constructor <;> simp [actualProd]
  | cons z zs ih =>
    exact (h z List.mem_cons_self).un j |>.mul
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem products (zs : List (Slot J A)) (r : ℝ) (h : ∀ z ∈ zs, Good P t pick r z) :
    t.Q (repProd zs - P.block (fun i => actualProd zs (pick i))) ≤ loss zs.length * r := by
  induction zs with
  | nil => simp [repProd, actualProd, P.block_one, loss]
  | cons z zs ih =>
    have hz := h z List.mem_cons_self
    have ht := fun a ha => h a (List.mem_cons_of_mem z (l := zs) ha)
    let U i := z.actual (pick i)
    let V i := actualProd zs (pick i)
    have huv : ∀ i, Un (V i) := fun i => prod_un P t pick zs r ht (pick i)
    have he :
        repProd (z :: zs) - P.block (fun i => actualProd (z :: zs) (pick i)) =
        (z.rep * (repProd zs - P.block V) + (z.rep - P.block U) * P.block V) +
          (P.block U * P.block V - P.block (fun i => U i * V i)) := by
      change z.rep * repProd zs - P.block (fun i => U i * V i) = _
      noncomm_ring
    have ha : t.Q (z.rep * (repProd zs - P.block V)) ≤ loss zs.length * r := by
      rw [t.un_left hz.un_rep]
      exact ih ht
    have hb := (P.contract_right t V huv _).trans hz.approx
    have hc := (P.mul_first t U V huv).trans hz.leak
    rw [he, List.length_cons, loss]
    refine (t.plus _ _).trans ?_
    have hab := t.plus (z.rep * (repProd zs - P.block V)) ((z.rep - P.block U) * P.block V)
    change t.Q ((z.rep - P.block U) * P.block V) ≤ r at hb
    linarith only [ha, hb, hc, hab]

/-- The only sum over instances is over the actual global test errors.
Replacing the slots and controlling leakage are charged by arity alone. -/
theorem tests [Fintype J] (lhs rhs : List (Slot J A)) (r : ℝ)
    (hl : ∀ z ∈ lhs, Good P t pick r z) (hr : ∀ z ∈ rhs, Good P t pick r z) :
    t.Q (repProd lhs - repProd rhs) ≤
      4 * (loss lhs.length + loss rhs.length) * r +
      2 * ∑ j, t.Q (actualProd lhs j - actualProd rhs j) := by
  let L := P.block (fun i => actualProd lhs (pick i))
  let R := P.block (fun i => actualProd rhs (pick i))
  have hc : t.Q (L-R) ≤ ∑ j, t.Q (actualProd lhs j - actualProd rhs j) := by
    unfold L R
    rw [P.block_sub]
    exact P.grouped t (fun j => actualProd lhs j - actualProd rhs j) pick
  have ha : t.Q (repProd lhs - L) ≤ loss lhs.length * r := products P t pick _ _ hl
  have hb : t.Q (repProd rhs - R) ≤ loss rhs.length * r := products P t pick _ _ hr
  have he : repProd lhs - repProd rhs =
      ((repProd lhs - L) - (repProd rhs - R)) + (L - R) := by abel
  rw [he]
  refine (t.plus _ _).trans ?_
  linarith only [ha, hb, hc, t.minus (repProd lhs - L) (repProd rhs - R)]

end Slot
end Sec7
