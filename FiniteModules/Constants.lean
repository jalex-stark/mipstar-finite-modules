import FiniteModules.Present
import FiniteModules.Steinberg
import FiniteModules.Tests

/-! A finite presentation with exactly the prescribed root letters. The same
relators support *every* Steinberg realization carrying the binary table. -/
noncomputable section
namespace FiniteModules.BinaryTable
open Sec4.Characters Sec5.Linearize Sec7 Improve.Bit Improve.Bit.Binary Improve.Bit.Canonical
variable {m : ℕ} {S O G : Type} [Group G]

theorem onto (g : Auto m) : ∃ w, mat w = g := by
  apply generate (P := fun u => ∃ w, mat w = u) Finset.univ _ _ g (by intro i hi; simp at hi)
  · exact ⟨[],rfl⟩
  · intro i j ij _ u h
    obtain ⟨w,hw⟩ := h
    refine ⟨off ij :: w,?_⟩
    rw [mat,hw]
    apply AddEquiv.ext
    exact fun v => RankTail.transv_inv i j ij (u v)

def spelling (S : Type) : List (Pair m) → FreeGroup (Letter m S)
  | [] => 1
  | p :: w => FreeGroup.of (p,none) * spelling S w

def word (S : Type) (u : Auto m) := spelling S (onto u).choose

def transvection (p : Pair m) := RankTail.tr p.val.1 p.val.2 p.property

def extra (m : ℕ) (S : Type) : Set (FreeGroup (Letter m S)) :=
  {word S (AddEquiv.refl _)} ∪
  Set.range (fun p : Auto m × Auto m =>
    word S (p.1.trans p.2) * (word S p.2 * word S p.1)⁻¹) ∪
  Set.range (fun p : Pair m => word S (transvection p) * (FreeGroup.of (p,none))⁻¹)

lemma finite (m : ℕ) (S : Type) : (extra m S).Finite := by
  letI : Finite (Auto m) := Finite.of_injective (fun g : Auto m => (g : V m → V m))
    (fun _ _ h => AddEquiv.ext (congrFun h))
  exact ((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)

def Table (f : Letter m S → G) (c : Auto m → G) : Prop :=
  c (AddEquiv.refl _) = 1 ∧ (∀ g u, c (g.trans u) = c u * c g) ∧
    ∀ p, c (transvection p) = f (p,none)

theorem holds {f : Letter m S → G} {c : Auto m → G} (h : Table f c) :
    Present.Holds f (extra m S) := by
  have ev (w : List (Pair m)) : FreeGroup.lift f (spelling S w) = c (mat w) := by
    induction w with
    | nil => rw [spelling,mat,map_one,h.1]
    | cons p w ih =>
      rw [spelling,mat,map_mul,FreeGroup.lift_apply_of,ih,Binary.row,h.2.1]
      rw [← h.2.2 p]
      rfl
  have hw (u : Auto m) : FreeGroup.lift f (word S u) = c u := by
    rw [word,ev,(onto u).choose_spec]
  rintro w ((h₀ | ⟨⟨g,u⟩,rfl⟩) | ⟨p,rfl⟩)
  · rw [Set.mem_singleton_iff] at h₀
    rw [h₀,hw,h.1]
  · rw [map_mul,map_inv,map_mul,hw,hw,hw,h.2.1,mul_inv_cancel]
  · rw [map_mul,map_inv,FreeGroup.lift_apply_of,hw,h.2.2,mul_inv_cancel]

variable {eqs : O → List S × Option (List S)} {l : ℕ} {rel : Fin l → List (Symbols m S)}

theorem constant_table {L : Improve.Bit.System m (Presented eqs) (GroupOf rel)}
    (named : Named L) (h : extra m S ⊆ Prepared.presentation rel) : Nonempty (Constants L) := by
  let π := PresentedGroup.mk (Prepared.presentation rel)
  refine ⟨⟨fun g => π (word S g),PresentedGroup.one_of_mem (h (.inl (.inl rfl))),?_,?_⟩⟩
  · intro g u
    have e := h (show word S (g.trans u) * (word S u * word S g)⁻¹ ∈ extra m S from
      .inl (.inr ⟨(g,u),rfl⟩))
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem e).trans (map_mul _ _ _)
  · intro i j ij
    have e := h (show word S (transvection (off ij)) * (FreeGroup.of (off ij,none))⁻¹ ∈
      extra m S from .inr ⟨off ij,rfl⟩)
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem e).trans (named (off ij,none))

/-- Preservation on all matrix models will follow by applying this to their
elementary transvections. The hypothesis mentions only the binary table. -/
def Models (eqs : O → List S × Option (List S)) (rel : Fin l → List (Symbols m S)) : Prop :=
  ∀ (G : Type) [Group G] (L : Improve.Bit.System m (Presented eqs) G) (c : Auto m → G),
    Table (fun p => L.x p.1.val.1 p.1.val.2 (coeff eqs p.2)) c →
    Present.Holds (fun p => L.x p.1.val.1 p.1.val.2 (coeff eqs p.2)) (Prepared.presentation rel)

theorem presentation [Fintype S] [Fintype O] (fp : Published.EJFinitePresentation)
    (hl : Long eqs) (hm : 4 ≤ m) :
    ∃ l, ∃ rel : Fin l → List (Symbols m S),
      (∃ L : Improve.Bit.System m (Presented eqs) (GroupOf rel), Named L ∧ Nonempty (Constants L)) ∧
      Models eqs rel := by
  letI := nontrivial_ring hl
  obtain ⟨R,hR,hr,desc⟩ := Present.relabel (Roots.letter eqs m)
    (fp _ (RingData.finite_presentation eqs) m hm) (Roots.generates eqs hm)
  obtain ⟨l,r,he⟩ := Present.enumerate _ (hR.union (finite m S))
  have sub : R ⊆ Prepared.presentation r := by rw [he]; exact Set.subset_union_left
  have sub' : extra m S ⊆ Prepared.presentation r := by rw [he]; exact Set.subset_union_right
  obtain ⟨φ,hφ⟩ := desc (GroupOf r) PresentedGroup.of
    (fun w hw => Present.canonical _ _ (sub hw))
  let L := Roots.push (Roots.system (Presented eqs) hm) φ
  have named : Named L := fun p => (hφ p).symm
  refine ⟨l,r,⟨L,named,constant_table named sub'⟩,?_⟩
  intro G _ T c hc
  obtain ⟨ψ,hψ⟩ := Roots.extend T
  have hf : (fun p : Letter m S => ψ (Roots.letter eqs m p)) =
      fun p => T.x p.1.val.1 p.1.val.2 (coeff eqs p.2) :=
    funext fun p => hψ _ _ p.1.property _
  have h₁ := Present.descends hr ψ
  rw [hf] at h₁
  rw [he]
  exact fun w hw => hw.elim (h₁ w) (holds hc w)

end FiniteModules.BinaryTable
