import Support.Sec7.Smooth
import Support.Sec7.Trace
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Transferring a real group algebra certificate through approximate relators

Words live in the actual free group. The sum of squares is assumed only
in the presented group algebra. We lift it, prove a norm estimate with
a constant independent of the action, and apply the smoothing lemmas.

The predicate 'good' allows testing the relators on an invariant subset
of the Hilbert unit ball, such as the operator-norm contractions in a
matrix space with normalized trace. No ambient operator-norm estimate
on the relator defects is assumed.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace Sec7.Certificate

variable {S : Type*}

/-- Count the defining relators in a formal proof of triviality.
Inverting a proof or conjugating by a word costs no extra relators. -/
inductive Derivation (R : Set (FreeGroup S)) : FreeGroup S → ℕ → Prop where
  | one : Derivation R 1 0
  | rel {u} : u ∈ R → Derivation R u 1
  | mul {u v m n} : Derivation R u m → Derivation R v n → Derivation R (u * v) (m + n)
  | inv {u m} : Derivation R u m → Derivation R u⁻¹ m
  | conj {u m} (g : FreeGroup S) : Derivation R u m → Derivation R (g * u * g⁻¹) m

/-- Every equality in the presented group admits such a finite proof. -/
theorem derive {R : Set (FreeGroup S)} {u v : FreeGroup S}
    (h : PresentedGroup.mk R u = PresentedGroup.mk R v) :
    ∃ k, Derivation R (u * v⁻¹) k := by
  let H : Subgroup (FreeGroup S) :=
    { carrier := {w | ∃ k, Derivation R w k}
      one_mem' := ⟨0, .one⟩
      mul_mem' := by
        rintro _ _ ⟨m, hm⟩ ⟨n, hn⟩
        exact ⟨m + n, .mul hm hn⟩
      inv_mem' := by
        rintro _ ⟨m, hm⟩
        exact ⟨m, .inv hm⟩ }
  haveI : H.Normal := by
    constructor
    rintro u ⟨m, hm⟩ g
    exact ⟨m, .conj g hm⟩
  have hl : Subgroup.normalClosure R ≤ H :=
    Subgroup.normalClosure_le_normal fun _ hu => ⟨1, .rel hu⟩
  apply hl
  apply PresentedGroup.mk_eq_one_iff.mp
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-- Representatives and proof lengths depend solely on the presentation. -/
def rep (R : Set (FreeGroup S)) : PresentedGroup R → FreeGroup S :=
  Function.surjInv (PresentedGroup.mk_surjective R)

@[simp] theorem mk_rep (R : Set (FreeGroup S)) (x : PresentedGroup R) :
    PresentedGroup.mk R (rep R x) = x :=
  Function.surjInv_eq (PresentedGroup.mk_surjective R) x

def steps (R : Set (FreeGroup S)) (u : FreeGroup S) : ℕ :=
  Classical.choose (derive (u := u) (mk_rep R (PresentedGroup.mk R u)).symm)

theorem steps_spec (R : Set (FreeGroup S)) (u : FreeGroup S) :
    Derivation R (u * (rep R (PresentedGroup.mk R u))⁻¹) (steps R u) :=
  Classical.choose_spec (derive (u := u) (mk_rep R (PresentedGroup.mk R u)).symm)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ρ : FreeGroup S →* Module.End ℝ V}
    {good : V → Prop} {R : Set (FreeGroup S)} {ε : ℝ}

/-- Real orthogonal word evaluation, exact on the free group, with
approximate relations tested only on the indicated invariant domain. -/
structure Tests (ρ : FreeGroup S →* Module.End ℝ V) (good : V → Prop)
    (R : Set (FreeGroup S)) (ε : ℝ) : Prop where
  iso : ∀ g x, ‖ρ g x‖ = ‖x‖
  stable : ∀ g x, good x → good (ρ g x)
  bounded : ∀ x, good x → ‖x‖ ≤ 1
  rel : ∀ u ∈ R, ∀ x, good x → ‖ρ u x - x‖ ≤ ε

private theorem act_mul (ρ : FreeGroup S →* Module.End ℝ V) (u v : FreeGroup S) (x : V) :
    ρ (u * v) x = ρ u (ρ v x) := by rw [map_mul, Module.End.mul_apply]

private theorem act_inv (ρ : FreeGroup S →* Module.End ℝ V) (u : FreeGroup S) (x : V) :
    ρ u (ρ u⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- A derivation of length m incurs at most m times the generator-test error. -/
theorem Tests.derivation_bound (h : Tests ρ good R ε) {u : FreeGroup S} {m : ℕ}
    (d : Derivation R u m) (x : V) (hx : good x) :
    ‖ρ u x - x‖ ≤ (m : ℝ) * ε := by
  induction d generalizing x with
  | one => simp
  | rel hr => simpa using h.rel _ hr x hx
  | @mul u v m n _ _ ihu ihv =>
    rw [act_mul, Nat.cast_add, add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ρ v x) _).trans
      (add_le_add (ihu _ (h.stable v x hx)) (ihv x hx))
  | @inv u m _ ih =>
    have hi := ih _ (h.stable u⁻¹ x hx)
    rwa [act_inv, norm_sub_rev] at hi
  | @conj u m g _ ih =>
    have hi := ih _ (h.stable g⁻¹ x hx)
    rw [← h.iso g, map_sub, act_inv] at hi
    rw [act_mul, act_mul]
    exact hi

theorem Tests.compare (h : Tests ρ good R ε) {u v : FreeGroup S} {m : ℕ}
    (d : Derivation R (u * v⁻¹) m) (x : V) (hx : good x) :
    ‖ρ u x - ρ v x‖ ≤ (m : ℝ) * ε := by
  have hd := h.derivation_bound d _ (h.stable v x hx)
  rwa [← act_mul, mul_assoc, inv_mul_cancel, mul_one] at hd

/-- Evaluation extends multiplicatively to the real group algebra. -/
def ev (ρ : FreeGroup S →* Module.End ℝ V) :
    MonoidAlgebra ℝ (FreeGroup S) →ₐ[ℝ] Module.End ℝ V :=
  MonoidAlgebra.lift ℝ _ _ ρ

theorem ev_apply (ρ : FreeGroup S →* Module.End ℝ V)
    (f : MonoidAlgebra ℝ (FreeGroup S)) (x : V) :
    ev ρ f x = ∑ u ∈ f.support, f u • ρ u x := by
  simp only [ev, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- Sum of absolute coefficient times proof length, independent of dimension. -/
def cost (R : Set (FreeGroup S)) (f : MonoidAlgebra ℝ (FreeGroup S)) : ℝ :=
  ∑ u ∈ f.support, |f u| * (steps R u : ℝ)

theorem cost_nonneg (R : Set (FreeGroup S)) (f : MonoidAlgebra ℝ (FreeGroup S)) :
    0 ≤ cost R f := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

/-- A residual vanishing in the presented group algebra has a small evaluation
on every admissible vector, even if it is large on other unit vectors. -/
theorem Tests.residual_bound (h : Tests ρ good R ε)
    (f : MonoidAlgebra ℝ (FreeGroup S))
    (hf : MonoidAlgebra.mapDomain (PresentedGroup.mk R) f = 0)
    (x : V) (hx : good x) : ‖ev ρ f x‖ ≤ cost R f * ε := by
  let a := fun u : FreeGroup S => rep R (PresentedGroup.mk R u)
  have hzero : ∑ u ∈ f.support, f u • ρ (a u) x = 0 := by
    let L := fun v : PresentedGroup R => fun c : ℝ => c • ρ (rep R v) x
    have he := Finsupp.sum_mapDomain_index (s := f) (f := PresentedGroup.mk R)
      (h := L) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    change Finsupp.mapDomain (PresentedGroup.mk R) f = 0 at hf
    rw [hf, Finsupp.sum_zero_index] at he
    exact he.symm
  have he : ev ρ f x = ∑ u ∈ f.support, f u • (ρ u x - ρ (a u) x) := by
    simp only [ev_apply, smul_sub, sum_sub_distrib, hzero, sub_zero]
  rw [he, cost, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.compare (steps_spec R u) x hx) (abs_nonneg _)

section Algebra

/-- The real group algebra involution inverts group elements and fixes scalars. -/
def adj {G : Type*} [Group G] (z : MonoidAlgebra ℝ G) : MonoidAlgebra ℝ G :=
  MonoidAlgebra.mapDomain (fun g : G => g⁻¹) z

/-- Map the free group algebra to that of the presented group. -/
def push (R : Set (FreeGroup S)) :
    MonoidAlgebra ℝ (FreeGroup S) →ₐ[ℝ] MonoidAlgebra ℝ (PresentedGroup R) :=
  MonoidAlgebra.mapDomainAlgHom ℝ ℝ (PresentedGroup.mk R)

/-- The chosen lift is only linear. Multiplicativity is used for 'push' and 'ev'. -/
def liftPoly (R : Set (FreeGroup S)) (z : MonoidAlgebra ℝ (PresentedGroup R)) :
    MonoidAlgebra ℝ (FreeGroup S) :=
  MonoidAlgebra.mapDomain (rep R) z

@[simp] theorem push_lift (R : Set (FreeGroup S)) (z : MonoidAlgebra ℝ (PresentedGroup R)) :
    push R (liftPoly R z) = z := by
  change Finsupp.mapDomain (PresentedGroup.mk R) (Finsupp.mapDomain (rep R) z) = z
  have h : (PresentedGroup.mk R) ∘ rep R = id := funext (mk_rep R)
  rw [← Finsupp.mapDomain_comp, h, Finsupp.mapDomain_id]

@[simp] theorem push_adj (R : Set (FreeGroup S)) (z : MonoidAlgebra ℝ (FreeGroup S)) :
    push R (adj z) = adj (push R z) := by
  change Finsupp.mapDomain (PresentedGroup.mk R) (Finsupp.mapDomain Inv.inv z) =
    Finsupp.mapDomain Inv.inv (Finsupp.mapDomain (PresentedGroup.mk R) z)
  have h : (PresentedGroup.mk R) ∘ Inv.inv = Inv.inv ∘ (PresentedGroup.mk R) :=
    funext (fun u => map_inv (PresentedGroup.mk R) u)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, h]

private theorem inner_inv (h : ∀ g x, ‖ρ g x‖ = ‖x‖) (u : FreeGroup S) (x y : V) :
    ⟪x, ρ u y⟫_ℝ = ⟪ρ u⁻¹ x, y⟫_ℝ := by
  have ht := norm_add_sq_real (ρ u (ρ u⁻¹ x)) (ρ u y)
  rw [← map_add, h u _, h u _, h u y, act_inv] at ht
  linarith only [ht, norm_add_sq_real (ρ u⁻¹ x) y]

/-- The group algebra involution evaluates to the Hilbert adjoint even
when the relators hold only approximately. -/
theorem ev_adjoint (h : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (z : MonoidAlgebra ℝ (FreeGroup S)) (x y : V) :
    ⟪x, ev ρ z y⟫_ℝ = ⟪ev ρ (adj z) x, y⟫_ℝ := by
  have ha : ev ρ (adj z) x = ∑ u ∈ z.support, z u • ρ u⁻¹ x := by
    rw [ev_apply]
    exact Finsupp.sum_mapDomain_index (s := z) (f := Inv.inv)
      (h := fun u c => c • ρ u x) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  rw [ha, ev_apply]
  simp only [inner_sum, sum_inner, real_inner_smul_right, real_inner_smul_left,
    inner_inv h]

theorem ev_square (h : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (z : MonoidAlgebra ℝ (FreeGroup S)) (x : V) :
    ⟪x, ev ρ (adj z * z) x⟫_ℝ = ‖ev ρ z x‖ ^ 2 := by
  rw [map_mul, Module.End.mul_apply, real_inner_comm, ← ev_adjoint h z,
    real_inner_self_eq_norm_sq]

variable {J : Type*} [Fintype J]

/-- The certificate is an equality only after projection to the quotient.
The lifted Laplacian d can use the original formal inverse pairs. -/
def SOS (R : Set (FreeGroup S)) (d : MonoidAlgebra ℝ (FreeGroup S)) (κ : ℝ)
    (z : J → MonoidAlgebra ℝ (PresentedGroup R)) : Prop :=
  push R d * push R d - κ • push R d = ∑ j, adj (z j) * z j

def residual (R : Set (FreeGroup S)) (d : MonoidAlgebra ℝ (FreeGroup S)) (κ : ℝ)
    (z : J → MonoidAlgebra ℝ (PresentedGroup R)) : MonoidAlgebra ℝ (FreeGroup S) :=
  d * d - κ • d - ∑ j, adj (liftPoly R (z j)) * liftPoly R (z j)

variable {d : MonoidAlgebra ℝ (FreeGroup S)} {κ : ℝ}
    {z : J → MonoidAlgebra ℝ (PresentedGroup R)}

theorem SOS.vanish (hz : SOS R d κ z) :
    MonoidAlgebra.mapDomain (PresentedGroup.mk R) (residual R d κ z) = 0 := by
  change push R (residual R d κ z) = 0
  unfold SOS at hz
  simp only [residual, map_sub, map_mul, map_smul, map_sum, push_adj, push_lift, hz, sub_self]

/-- Exact quadratic form identity, with each square evaluated before
estimating the residual. -/
theorem residual_pairing (h : ∀ g x, ‖ρ g x‖ = ‖x‖) (hd : adj d = d)
    (κ : ℝ) (z : J → MonoidAlgebra ℝ (PresentedGroup R)) (x : V) :
    ⟪x, ev ρ (residual R d κ z) x⟫_ℝ =
      ‖ev ρ d x‖ ^ 2 - κ * ⟪x, ev ρ d x⟫_ℝ - ∑ j, ‖ev ρ (liftPoly R (z j)) x‖ ^ 2 := by
  have hd2 := ev_square h d x
  rw [hd] at hd2
  simp only [residual, map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, inner_sub_right, real_inner_smul_right, inner_sum, hd2, ev_square h]

/-- The constant multiplying ε is determined by the fixed quotient certificate
and presentation, before specifying the Hilbert space or the action. -/
theorem Tests.gap (h : Tests ρ good R ε) (hd : adj d = d) (hz : SOS R d κ z)
    (x : V) (hx : good x) :
    κ * ⟪x, ev ρ d x⟫_ℝ - cost R (residual R d κ z) * ε ≤ ‖ev ρ d x‖ ^ 2 := by
  let f := residual R d κ z
  have he : ‖ev ρ f x‖ ≤ cost R f * ε := h.residual_bound _ hz.vanish _ hx
  have hb : |⟪x, ev ρ f x⟫_ℝ| ≤ cost R f * ε :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (h.bounded x hx)).trans he)
  have hn : 0 ≤ ∑ j, ‖ev ρ (liftPoly R (z j)) x‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hlow := (abs_le.mp hb).1
  dsimp only [f] at hlow
  rw [residual_pairing h.iso hd] at hlow
  linarith only [hlow, hn]

/-- Interface to the finite and asymptotic estimates of Sec7.Smooth.
The orbit must stay inside the tested domain. -/
theorem Tests.orbit (h : Tests ρ good R ε) (hd : adj d = d) (hz : SOS R d κ z)
    (hform : ∀ v, 0 ≤ ⟪v, ev ρ d v⟫_ℝ ∧ ⟪v, ev ρ d v⟫_ℝ ≤ ‖v‖ ^ 2)
    (x : ℕ → V) (hx : ∀ i, x (i + 1) = x i - ev ρ d (x i))
    (hg : ∀ i, good (x i)) :
    Sec7.Smooth.Orbit x (fun i => ⟪x i, ev ρ d (x i)⟫_ℝ)
      κ (cost R (residual R d κ z) * ε) := by
  apply Sec7.Smooth.laplacian_orbit (ev ρ d) x _ hform hx
    (fun i => h.gap hd hz _ (hg i))
  intro v w
  rw [ev_adjoint h.iso, hd]

end Algebra

section Conjugation

variable {A : Type*} [Ring A] [StarRing A]

/-- Two-sided contraction in trace norm. For matrices this is exactly
the operator norm unit ball, acting on Hilbert-Schmidt space. -/
def Contract (t : Tr A) (a : A) : Prop :=
  ∀ b, t.Q (a * b) ≤ t.Q b ∧ t.Q (b * a) ≤ t.Q b

private theorem un_star {u : A} (h : Un u) : Un (star u) :=
  ⟨by simpa using h.right, by simpa using h.left⟩

theorem Contract.conjugate {t : Tr A} {a u : A} (ha : Contract t a) (hu : Un u) :
    Contract t (u * a * star u) := by
  intro b
  constructor
  · rw [mul_assoc, mul_assoc, t.un_left hu]
    exact (ha (star u * b)).1.trans (t.un_left (un_star hu) b).le
  · rw [← mul_assoc, ← mul_assoc, t.un_right (un_star hu)]
    exact (ha (b * u)).2.trans (t.un_right hu b).le

/-- A relator defect in the original trace 2-norm costs at most twice
as much after conjugation on a contraction, in squared form. -/
theorem Contract.relator {t : Tr A} {a u : A} (ha : Contract t a) (hu : Un u) :
    t.Q (u * a * star u - a) ≤ 4 * t.Q (u - 1) := by
  have he : (u * a * star u - a) * u = (u - 1) * a - a * (u - 1) := by
    rw [sub_mul, mul_assoc (u * a), hu.left, mul_one, sub_mul, one_mul, mul_sub, mul_one]
    noncomm_ring
  rw [← t.un_right hu (u * a * star u - a), he]
  refine (t.minus _ _).trans ?_
  linarith only [(ha (u - 1)).1, (ha (u - 1)).2]

/-- Identify the real Hilbert norm with normalized trace through an additive
coordinate map. Only the defining relators in the original matrices are tested.
The free group acts by conjugation by the given word unitaries. -/
theorem conjugation_tests (t : Tr A) (ht : t.Q 1 = 1) (embed : V →+ A)
    (hQ : ∀ x, t.Q (embed x) = ‖x‖ ^ 2)
    (U : FreeGroup S → A) (hu : ∀ u, Un (U u))
    (hact : ∀ u x, embed (ρ u x) = U u * embed x * star (U u))
    (hε : 0 ≤ ε) (hrel : ∀ u ∈ R, t.Q (U u - 1) ≤ ε ^ 2) :
    Tests ρ (fun x => Contract t (embed x)) R (2 * ε) := by
  constructor
  · intro u x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← hQ, ← hQ, hact, t.un_right (un_star (hu u)), t.un_left (hu u)]
  · intro u x hx
    rw [hact]
    exact hx.conjugate (hu u)
  · intro x hx
    have h := (hx 1).1
    rw [mul_one, hQ, ht] at h
    exact le_of_sq_le_sq (by simpa using h) zero_le_one
  · intro u hr x hx
    apply le_of_sq_le_sq _ (by positivity)
    rw [← hQ, map_sub, hact]
    refine (hx.relator (hu u)).trans ?_
    linarith only [hrel u hr]

end Conjugation

section Lazy

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Half the identity minus half the average over a finite list of words. -/
def lazyD (u : I → FreeGroup S) : MonoidAlgebra ℝ (FreeGroup S) :=
  (2 * (Fintype.card I : ℝ))⁻¹ •
    ∑ i, (1 - MonoidAlgebra.single (u i) (1 : ℝ))

/-- A symmetric list with formal inverses gives a self-adjoint lift before
passing to the presented group, including for abstract involutions. -/
theorem adj_lazy (u : I → FreeGroup S) (σ : Equiv.Perm I)
    (hs : ∀ i, u (σ i) = (u i)⁻¹) : adj (lazyD u) = lazyD u := by
  let L : MonoidAlgebra ℝ (FreeGroup S) →ₗ[ℝ] MonoidAlgebra ℝ (FreeGroup S) :=
    Finsupp.lmapDomain ℝ ℝ Inv.inv
  have hL (w : FreeGroup S) : L (MonoidAlgebra.single w 1) =
      MonoidAlgebra.single w⁻¹ 1 := Finsupp.mapDomain_single
  have h1 : L 1 = 1 := by rw [MonoidAlgebra.one_def, hL, inv_one]
  change L (lazyD u) = lazyD u
  simp only [lazyD, map_smul, map_sum, map_sub, h1, hL, ← hs]
  exact congrArg (fun f : MonoidAlgebra ℝ (FreeGroup S) =>
    (2 * (Fintype.card I : ℝ))⁻¹ • f) (Equiv.sum_comp σ
    (fun i => (1 : MonoidAlgebra ℝ (FreeGroup S)) - MonoidAlgebra.single (u i) 1))

theorem ev_lazy (ρ : FreeGroup S →* Module.End ℝ V) (u : I → FreeGroup S) (x : V) :
    ev ρ (lazyD u) x =
      (2 * (Fintype.card I : ℝ))⁻¹ • ∑ i, (x - ρ (u i) x) := by
  simp only [lazyD, ev, map_smul, map_sum, map_sub, map_one, MonoidAlgebra.lift_single,
    one_smul, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.one_apply]

variable [Nonempty I]

/-- The exact normalization of the displacement energy. -/
theorem lazy_energy (h : ∀ g x, ‖ρ g x‖ = ‖x‖) (u : I → FreeGroup S) (x : V) :
    4 * (Fintype.card I : ℝ) * ⟪x, ev ρ (lazyD u) x⟫_ℝ =
      ∑ i, ‖ρ (u i) x - x‖ ^ 2 := by
  have hsq (i : I) : ‖ρ (u i) x - x‖ ^ 2 = 2 * ⟪x, x - ρ (u i) x⟫_ℝ := by
    rw [norm_sub_rev, norm_sub_sq_real, h, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have factor : 4 * (Fintype.card I : ℝ) * (2 * (Fintype.card I : ℝ))⁻¹ = 2 := by
    rw [← div_eq_mul_inv, div_eq_iff (by positivity)]
    ring
  rw [ev_lazy, real_inner_smul_right, inner_sum, ← mul_assoc, factor, mul_sum]
  exact sum_congr rfl fun i _ => (hsq i).symm

theorem lazy_form (h : ∀ g x, ‖ρ g x‖ = ‖x‖) (u : I → FreeGroup S) (x : V) :
    0 ≤ ⟪x, ev ρ (lazyD u) x⟫_ℝ ∧ ⟪x, ev ρ (lazyD u) x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  have hc : 0 < 4 * (Fintype.card I : ℝ) := mul_pos (by norm_num)
    (Nat.cast_pos.mpr Fintype.card_pos)
  constructor
  · apply le_of_mul_le_mul_left _ hc
    rw [mul_zero, lazy_energy h]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · apply le_of_mul_le_mul_left _ hc
    rw [lazy_energy h]
    calc
      _ ≤ ∑ _ : I, 4 * ‖x‖ ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        have hh := norm_sub_le (ρ (u i) x) x
        rw [h] at hh
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hh).trans_eq (by ring)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The smoothing input from quotient squares and original matrix test errors.
The remaining orbit hypotheses are the update equation and preservation
of two-sided contraction along that particular orbit. -/
theorem conjugation_orbit {A : Type*} [Ring A] [StarRing A]
    (t : Tr A) (ht : t.Q 1 = 1) (embed : V →+ A)
    (hQ : ∀ x, t.Q (embed x) = ‖x‖ ^ 2)
    (U : FreeGroup S → A) (hu : ∀ u, Un (U u))
    (hact : ∀ u x, embed (ρ u x) = U u * embed x * star (U u))
    (hε : 0 ≤ ε) (hrel : ∀ u ∈ R, t.Q (U u - 1) ≤ ε ^ 2)
    (u : I → FreeGroup S) (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    {κ : ℝ} {z : J → MonoidAlgebra ℝ (PresentedGroup R)} (hz : SOS R (lazyD u) κ z)
    (x : ℕ → V) (hx : ∀ i, x (i + 1) = x i - ev ρ (lazyD u) (x i))
    (hg : ∀ i, Contract t (embed (x i))) :
    Sec7.Smooth.Orbit x (fun i => ⟪x i, ev ρ (lazyD u) (x i)⟫_ℝ)
      κ (cost R (residual R (lazyD u) κ z) * (2 * ε)) := by
  have h := conjugation_tests t ht embed hQ U hu hact hε hrel
  exact h.orbit (adj_lazy u σ hs) hz (lazy_form h.iso u) x hx hg

end Lazy

end Sec7.Certificate
