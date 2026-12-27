import Support.Sec5.Presentation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Module.RingHom
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Linearization of pointed actions for monomial presentations

The base point maps to the zero vector. Every other point maps to a separate
basis vector. A word that is everywhere the base point therefore acts by the
zero operator on the entire vector space. The empty word acts by the identity.
This makes the representation descend to the algebra with the given relations.
-/

noncomputable section
namespace Sec5.Linearize

variable {S Λ Q : Type}

abbrev K := ZMod 2

/-- Free associative word, with the listed order of multiplication. -/
def freeWord : List S → FreeAlgebra K S
  | [] => 1
  | s :: w => FreeAlgebra.ι K s * freeWord w

def freeRhs : Option (List S) → FreeAlgebra K S
  | none => 0
  | some v => freeWord v

def equations (rel : Λ → List S × Option (List S)) (x y : FreeAlgebra K S) : Prop :=
  ∃ l, x = freeWord (rel l).1 ∧ y = freeRhs (rel l).2

/-- The unital associative algebra on S with the given monomial relations. -/
abbrev Presented (rel : Λ → List S × Option (List S)) := RingQuot (equations rel)

def monomial (rel : Λ → List S × Option (List S)) (w : List S) : Presented rel :=
  RingQuot.mkAlgHom K (equations rel) (freeWord w)

def ModuleDetected (rel : Λ → List S × Option (List S)) (w : List S) : Prop :=
  ∃ (M : Type) (_ : Finite M) (_ : AddCommGroup M) (_ : Module (Presented rel) M),
    ∃ v : M, monomial rel w • v ≠ 0

/-- Free vector space on the points other than o. -/
abbrev Space (o : Q) := {q : Q // q ≠ o} →₀ K

lemma finite_space [Finite Q] (o : Q) : Finite (Space o) := by
  exact Finite.of_injective (fun v : Space o => (v : {q : Q // q ≠ o} → K))
    (fun _ _ h => Finsupp.ext (congrFun h))

def vec (o q : Q) : Space o := by
  classical
  exact if h : q ≠ o then Finsupp.single ⟨q,h⟩ 1 else 0

@[simp] lemma vec_base (o : Q) : vec o o = 0 := by simp [vec]

lemma vec_point (o : Q) (q : {x : Q // x ≠ o}) :
    vec o q.val = Finsupp.single q 1 := by
  simp [vec, q.property]

lemma vec_ne {o q : Q} (h : q ≠ o) : vec o q ≠ 0 := by
  rw [vec, dif_pos h]
  simp

/-- A generator acts on each basis vector by its pointed action. -/
def op (T : S → Q → Q) (o : Q) (s : S) : Module.End K (Space o) :=
  Finsupp.linearCombination K (fun q : {x : Q // x ≠ o} => vec o (T s q.val))

variable {T : S → Q → Q} {o : Q} {rel : Λ → List S × Option (List S)}

theorem op_vec (h : Satisfies T o rel) (s : S) (q : Q) :
    op T o s (vec o q) = vec o (T s q) := by
  by_cases he : q = o
  · subst q
    simp [h.fixed]
  · rw [vec_point o ⟨q, he⟩, op, Finsupp.linearCombination_single, one_smul]

def freeAction (T : S → Q → Q) (o : Q) :
    FreeAlgebra K S →ₐ[K] Module.End K (Space o) :=
  FreeAlgebra.lift K (op T o)

theorem word_vec (h : Satisfies T o rel) (w : List S) (q : Q) :
    freeAction T o (freeWord w) (vec o q) = vec o (eval T w q) := by
  induction w with
  | nil => rw [freeWord, map_one]; rfl
  | cons s w ih =>
    rw [freeWord, map_mul, Module.End.mul_apply, ih]
    rw [show freeAction T o (FreeAlgebra.ι K s) = op T o s from
      FreeAlgebra.lift_ι_apply _ _, op_vec h]
    rfl

theorem rhs_vec (h : Satisfies T o rel) (v : Option (List S)) (q : Q) :
    freeAction T o (freeRhs v) (vec o q) = vec o (rhs T o v q) := by
  cases v with
  | none => simp [freeRhs, rhs]
  | some w => exact word_vec h w q

lemma op_ext {u v : Module.End K (Space o)}
    (h : ∀ q, u (vec o q) = v (vec o q)) : u = v := by
  apply Finsupp.lhom_ext
  intro q b
  have he := h q.val
  rw [vec_point] at he
  rw [← Finsupp.smul_single_one q b, map_smul, map_smul, he]

/-- The laws hold as equalities of operators, including laws with zero RHS. -/
theorem operator_law (h : Satisfies T o rel) (l : Λ) :
    freeAction T o (freeWord (rel l).1) = freeAction T o (freeRhs (rel l).2) := by
  apply op_ext
  intro q
  rw [word_vec h, rhs_vec h, h.law l q]

/-- Genuine representation of the presented algebra. -/
def representation (h : Satisfies T o rel) :
    Presented rel →ₐ[K] Module.End K (Space o) :=
  RingQuot.liftAlgHom K ⟨freeAction T o, by
    intro x y hxy
    obtain ⟨l,rfl,rfl⟩ := hxy
    exact operator_law h l⟩

theorem representation_vec (h : Satisfies T o rel) (w : List S) (q : Q) :
    representation h (monomial rel w) (vec o q) = vec o (eval T w q) := by
  rw [representation, monomial, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact word_vec h w q

theorem to_module (w : List S) (hd : Detected rel w) : ModuleDetected rel w := by
  obtain ⟨Q,hQ,T,o,h,q,hq⟩ := hd
  letI : Finite Q := hQ
  letI : Module (Presented rel) (Space o) := Module.compHom _ (representation h).toRingHom
  refine ⟨Space o, finite_space o, inferInstance, inferInstance, vec o q, ?_⟩
  change representation h (monomial rel w) (vec o q) ≠ 0
  rw [representation_vec]
  exact vec_ne hq

section Converse

variable (rel : Λ → List S × Option (List S)) {M : Type}
    [AddCommGroup M] [Module (Presented rel) M]

def act (s : S) (v : M) : M := monomial rel [s] • v

lemma eval_act (w : List S) (v : M) :
    eval (act rel) w v = monomial rel w • v := by
  induction w with
  | nil => simp [eval, monomial, freeWord]
  | cons s w ih =>
    change monomial rel [s] • eval (act rel) w v = _
    rw [ih, ← mul_smul]
    simp only [monomial, freeWord, mul_one, map_mul]

theorem act_satisfies : Satisfies (act rel) (0 : M) rel := by
  refine ⟨fun s => smul_zero _ , fun l v => ?_⟩
  have he : monomial rel (rel l).1 =
      RingQuot.mkAlgHom K (equations rel) (freeRhs (rel l).2) :=
    RingQuot.mkAlgHom_rel K (s := equations rel) ⟨l,rfl,rfl⟩
  rw [eval_act, he]
  cases (rel l).2 with
  | none => simp [freeRhs, rhs]
  | some w => exact (eval_act rel w v).symm

theorem to_pointed (w : List S) (hd : ModuleDetected rel w) : Detected rel w := by
  obtain ⟨M,hM,hadd,hmod,v,hv⟩ := hd
  letI : AddCommGroup M := hadd
  letI : Module (Presented rel) M := hmod
  refine ⟨M,hM,act rel,0,act_satisfies rel,v,?_⟩
  rw [eval_act]
  exact hv

theorem detected_iff (w : List S) : Detected rel w ↔ ModuleDetected rel w :=
  ⟨to_module w, to_pointed rel w⟩

end Converse


end Sec5.Linearize
