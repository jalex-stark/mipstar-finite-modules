import FiniteModules.Present

/-! One finite table presentation for every number of additive axes.
Each ordered pair may have a degenerate center, even if the axes coincide. -/
noncomputable section
namespace FiniteModules.Heis
open Sec7
variable {G F I : Type} [Group G] [Field F]

def Additive (U : F → G) := ∀ a b, U (a+b) = U a * U b

lemma Additive.zero {U : F → G} (h : Additive U) : U 0 = 1 := by
  have e := h 0 0
  rw [zero_add] at e
  exact (mul_left_cancel (show U 0 * 1 = U 0 * U 0 by rw [mul_one]; exact e)).symm

lemma Additive.neg {U : F → G} (h : Additive U) (a) : U (-a) = (U a)⁻¹ := by
  symm
  exact inv_eq_of_mul_eq_one_right (by rw [← h,add_neg_cancel,h.zero])

structure Pair (U V Z : F → G) : Prop where
  add : Additive Z
  left : ∀ a b, Z a * U b = U b * Z a
  right : ∀ a b, Z a * V b = V b * Z a
  law : ∀ a b, U a * V b = Z (a*b) * (V b * U a)

def comm (U V : F → G) (a : F) := U a * V 1 * (V 1 * U a)⁻¹

theorem Pair.canonical {U V Z : F → G} (h : Pair U V Z) : Pair U V (comm U V) := by
  have e : comm U V = Z := by
    funext a
    rw [comm,h.law,mul_one,mul_inv_cancel_right]
  rwa [e]

theorem Pair.reverse {U V Z : F → G} (h : Pair U V Z) (two : ∀ a : F, a+a = 0) :
    Pair V U Z := by
  refine ⟨h.add,h.right,h.left,fun a b => ?_⟩
  rw [h.law,mul_comm b a,← mul_assoc,← h.add,two,h.add.zero,one_mul]

lemma commute {U V : F → G} (h : ∀ a b, U a * V b = V b * U a) :
    Pair U V (fun _ => 1) := by
  exact ⟨fun _ _ => (one_mul _).symm,fun _ _ => by rw [one_mul,mul_one],
    fun _ _ => by rw [one_mul,mul_one],fun a b => by rw [one_mul,h]⟩

def axis (u : I × F → G) (i : I) (a : F) := u (i,a)
def center (u : I × F → G) (i j : I) := comm (axis u i) (axis u j)

def Laws (u : I × F → G) : Prop :=
  (∀ i, Additive (axis u i)) ∧ ∀ i j, Pair (axis u i) (axis u j) (center u i j)

abbrev Row (I F : Type) := I × I × F × F

def relations (I F : Type) [Field F] : Set (FreeGroup (I × F)) :=
  let U := axis (FreeGroup.of (α := I × F))
  let Z := center (FreeGroup.of (α := I × F))
  Set.range (fun (p : I × F × F) =>
    U p.1 (p.2.1+p.2.2) * (U p.1 p.2.1 * U p.1 p.2.2)⁻¹) ∪
  Set.range (fun (p : Row I F) =>
    let (i,j,a,b) := p
    Z i j (a+b) * (Z i j a * Z i j b)⁻¹) ∪
  Set.range (fun (p : Row I F) =>
    let (i,j,a,b) := p
    Z i j a * U i b * (U i b * Z i j a)⁻¹) ∪
  Set.range (fun (p : Row I F) =>
    let (i,j,a,b) := p
    Z i j a * U j b * (U j b * Z i j a)⁻¹) ∪
  Set.range (fun (p : Row I F) =>
    let (i,j,a,b) := p
    U i a * U j b * (Z i j (a*b) * (U j b * U i a))⁻¹)

lemma finite [Finite I] [Finite F] : (relations I F).Finite :=
  ((((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)

omit [Field F] in
lemma lift_axis (u : I × F → G) (i a) :
    FreeGroup.lift u (axis FreeGroup.of i a) = axis u i a := FreeGroup.lift_apply_of

lemma lift_center (u : I × F → G) (i j a) :
    FreeGroup.lift u (center FreeGroup.of i j a) = center u i j a := by
  simp only [center,comm,map_mul,map_inv,lift_axis]

private lemma forall_union {A : Type} {s t : Set A} {P : A → Prop} :
    (∀ w ∈ s ∪ t, P w) ↔ (∀ w ∈ s, P w) ∧ (∀ w ∈ t, P w) :=
  ⟨fun h => ⟨fun w hw => h w (.inl hw),fun w hw => h w (.inr hw)⟩,
    fun h w hw => hw.elim (h.1 w) (h.2 w)⟩

theorem iff_laws (u : I × F → G) : Present.Holds u (relations I F) ↔ Laws u := by
  constructor
  · intro h
    unfold Present.Holds relations at h
    simp only [forall_union,Set.forall_mem_range,Row,Prod.forall,map_mul,map_inv,lift_axis,
      lift_center,mul_inv_eq_one] at h
    obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
    exact ⟨ha,fun i j => ⟨hb i j,hc i j,hd i j,he i j⟩⟩
  · rintro ⟨hu,hz⟩
    unfold Present.Holds relations
    simp only [forall_union,Set.forall_mem_range,Row,Prod.forall,map_mul,map_inv,lift_axis,
      lift_center,mul_inv_eq_one]
    exact ⟨⟨⟨⟨hu,fun i j => (hz i j).add⟩,fun i j => (hz i j).left⟩,
      fun i j => (hz i j).right⟩,fun i j => (hz i j).law⟩

theorem presentation (I F : Type) [Field F] [Finite I] [Finite F] :
    ∃ l, ∃ rel : Fin l → List ((I × F) ⊕ (I × F)),
      Laws (PresentedGroup.of (rels := Prepared.presentation rel)) ∧
      ∀ (G : Type) [Group G] (u : I × F → G), Laws u → Present.Holds u (Prepared.presentation rel) := by
  obtain ⟨l,rel,hr⟩ := Present.enumerate _ (finite (I := I) (F := F))
  refine ⟨l,rel,?_⟩
  rw [hr]
  exact ⟨(iff_laws _).mp (Present.canonical _),fun _ _ u => (iff_laws u).mpr⟩

end FiniteModules.Heis
