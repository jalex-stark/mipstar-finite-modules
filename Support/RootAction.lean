import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card

/-!
The coordinate form of Lemma "action" in algebra.tex.
Only the displayed root identities on an additive abelian group are used.
The scalar ring need not be commutative. No characteristic assumption is needed.
-/

noncomputable section
namespace SteinbergAction

/-- The three Steinberg identities evaluated on vectors. Diagonal entries of
`x` are unused. Four coordinates already suffice. -/
structure Roots (m : ℕ) (R U : Type*) [Ring R] [AddCommGroup U] where
  rank : 4 ≤ m
  x : Fin m → Fin m → R → (U →+ U)
  root_add : ∀ {i j}, i ≠ j → ∀ (r s : R) (u : U),
    x i j (r+s) u = x i j r (x i j s u)
  disjoint : ∀ {i j k l}, i ≠ j → k ≠ l → i ≠ l → j ≠ k → ∀ (r s : R) (u : U),
    x i j r (x k l s u) = x k l s (x i j r u)
  chain : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → ∀ (r s : R) (u : U),
    x i j r (x j k s u) = x i k (r*s) (x j k s (x i j r u))

namespace Roots
variable {m : ℕ} {R U : Type*} [Ring R] [AddCommGroup U] (T : Roots m R U)

/-- The two conditions on the values of a tuple at the basis vectors. -/
structure Compatible (a : Fin m → U) : Prop where
  fixed : ∀ {l k i}, l ≠ k → k ≠ i → ∀ s, T.x l k s (a i) = a i
  unit : ∀ {i j}, i ≠ j → T.x i j 1 (a j) = a j + a i

def W : AddSubgroup (Fin m → U) where
  carrier := {a | T.Compatible a}
  zero_mem' := by
    constructor
    · intro l k i hlk hki s
      exact map_zero _
    · intro i j hij
      simp
  add_mem' := by
    intro a b ha hb
    change T.Compatible a at ha
    change T.Compatible b at hb
    constructor
    · intro l k i hlk hki s
      simp only [Pi.add_apply, map_add, ha.fixed hlk hki, hb.fixed hlk hki]
    · intro i j hij
      simp only [Pi.add_apply, map_add, ha.unit hij, hb.unit hij]
      exact add_add_add_comm _ _ _ _
  neg_mem' := by
    intro a ha
    change T.Compatible a at ha
    constructor
    · intro l k i hlk hki s
      simp only [Pi.neg_apply, map_neg, ha.fixed hlk hki]
    · intro i j hij
      simp only [Pi.neg_apply, map_neg, ha.unit hij, neg_add]

theorem compatible (a : T.W) : T.Compatible a.val := a.property

/-- The new coordinate is independent of the choice of input coordinate. -/
theorem independent (a : T.W) (r : R) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) :
    T.x i j r (a.val j) - a.val j = T.x i k r (a.val k) - a.val k := by
  by_cases hjk : j = k
  · subst j
    rfl
  have ha := T.compatible a
  have h := T.chain hij hjk hik r 1 (a.val k)
  rw [ha.fixed hij hjk, ha.unit hjk, mul_one, map_add, map_add, ha.fixed hij hjk,
      ha.fixed hik (Ne.symm hjk)] at h
  apply sub_eq_sub_iff_add_eq_add.mpr
  rwa [add_comm (T.x i j r (a.val j))]

include T in
theorem spare (i k l : Fin m) : ∃ j : Fin m, j ≠ i ∧ j ≠ k ∧ j ≠ l := by
  have h : ({i,k,l} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h₁ := Finset.card_insert_le i ({k,l} : Finset (Fin m))
    have h₂ := Finset.card_insert_le k ({l} : Finset (Fin m))
    rw [Finset.card_singleton] at h₂
    have := T.rank
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨j, by simpa using hj⟩

def pick (i : Fin m) := (T.spare i i i).choose

theorem pick_ne (i : Fin m) : i ≠ T.pick i := (T.spare i i i).choose_spec.1.symm

def b (r : R) (a : T.W) (i : Fin m) : U :=
  T.x i (T.pick i) r (a.val (T.pick i)) - a.val (T.pick i)

theorem b_eq (r : R) (a : T.W) {i j} (hij : i ≠ j) :
    T.b r a i = T.x i j r (a.val j) - a.val j :=
  T.independent a r (T.pick_ne i) hij

theorem x_eq (r : R) (a : T.W) {i j} (hij : i ≠ j) :
    T.x i j r (a.val j) = a.val j + T.b r a i := by
  rw [T.b_eq r a hij, add_comm, sub_add_cancel]

/-- A fourth index lets one commute the two roots and prove invariance. -/
theorem b_fixed (r : R) (a : T.W) {l k i} (hlk : l ≠ k) (hki : k ≠ i) (s : R) :
    T.x l k s (T.b r a i) = T.b r a i := by
  obtain ⟨j, hji, hjk, hjl⟩ := T.spare i k l
  rw [T.b_eq r a hji.symm, map_sub, T.disjoint hlk hji.symm hjl.symm hki,
    (T.compatible a).fixed hlk hjk.symm]

/-- The same calculation proves unit equivariance and the multiplication
law, with the order of the two ring elements retained. -/
theorem b_transvection (r : R) (a : T.W) {k i} (hki : k ≠ i) (s : R) :
    T.x k i s (T.b r a i) = T.b r a i + T.b (s*r) a k := by
  obtain ⟨j, hji, hjk, _⟩ := T.spare i k i
  have h := T.chain hki hji.symm hjk.symm s r (a.val j)
  rw [(T.compatible a).fixed hki hji.symm, T.x_eq r a hji.symm, map_add,
    (T.compatible a).fixed hki hji.symm, map_add, T.b_fixed r a hjk.symm hji,
    T.x_eq (s*r) a hjk.symm, add_assoc, add_comm (T.b (s*r) a k)] at h
  exact add_left_cancel h

theorem closed (r : R) (a : T.W) : T.Compatible (T.b r a) where
  fixed := fun hlk hki => T.b_fixed r a hlk hki
  unit := fun hij => by rw [T.b_transvection r a hij, one_mul]

/-- Scalar multiplication on the subgroup of compatible tuples. -/
def act (r : R) (a : T.W) : T.W := ⟨T.b r a, T.closed r a⟩

theorem act_apply (r : R) (a : T.W) {i j} (hij : i ≠ j) :
    (T.act r a).val i = T.x i j r (a.val j) - a.val j := T.b_eq r a hij

theorem mul_act (s r : R) (a : T.W) : T.act (s*r) a = T.act s (T.act r a) := by
  apply Subtype.ext
  funext i
  rw [T.act_apply s (T.act r a) (T.pick_ne i)]
  change T.b (s*r) a i = T.x i (T.pick i) s (T.b r a (T.pick i)) - T.b r a (T.pick i)
  rw [T.b_transvection r a (T.pick_ne i), add_comm, add_sub_cancel_right]

theorem one_act (a : T.W) : T.act 1 a = a := by
  apply Subtype.ext
  funext i
  rw [T.act_apply 1 a (T.pick_ne i), (T.compatible a).unit (T.pick_ne i),
    add_comm, add_sub_cancel_right]

theorem add_act (r s : R) (a : T.W) : T.act (r+s) a = T.act r a + T.act s a := by
  apply Subtype.ext
  funext i
  have hij := T.pick_ne i
  have h := T.root_add hij r s (a.val (T.pick i))
  rw [T.x_eq (r+s) a hij, T.x_eq s a hij, map_add, T.b_fixed s a hij hij.symm,
    T.x_eq r a hij, add_assoc] at h
  exact add_left_cancel h

theorem zero_act (a : T.W) : T.act 0 a = 0 := by
  have h := T.add_act 0 0 a
  rw [zero_add] at h
  exact add_left_cancel (show T.act 0 a + T.act 0 a = T.act 0 a + 0 by
    rw [← h, add_zero])

theorem act_add (r : R) (a c : T.W) : T.act r (a+c) = T.act r a + T.act r c := by
  apply Subtype.ext
  funext i
  change T.b r (a+c) i = T.b r a i + T.b r c i
  have hij := T.pick_ne i
  rw [T.b_eq r (a+c) hij, T.b_eq r a hij, T.b_eq r c hij]
  change T.x i (T.pick i) r (a.val (T.pick i) + c.val (T.pick i)) -
    (a.val (T.pick i) + c.val (T.pick i)) = _
  rw [map_add, add_sub_add_comm]

theorem act_zero (r : R) : T.act r 0 = 0 := by
  apply Subtype.ext
  funext i
  change T.x i (T.pick i) r 0 - 0 = 0
  rw [map_zero, sub_zero]

/-- The left module structure from the root action. -/
def leftModule : Module R T.W where
  smul := T.act
  mul_smul := T.mul_act
  one_smul := T.one_act
  add_smul := T.add_act
  zero_smul := T.zero_act
  smul_add := T.act_add
  smul_zero := T.act_zero

/-- The coordinate formula holds for every choice of the other index. -/
theorem module_formula :
    letI := T.leftModule
    ∀ (r : R) (a : T.W) {i j}, i ≠ j →
      (r • a).val i = T.x i j r (a.val j) - a.val j := by
  letI := T.leftModule
  exact fun r a _ _ hij => T.act_apply r a hij


end Roots
end SteinbergAction
