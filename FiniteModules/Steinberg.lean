import FiniteModules.Ring
import Support.QuotCanonical

/-! Universal Steinberg system and generation in the actual clock ring. -/
noncomputable section
namespace FiniteModules.Roots
open Published Sec5.Linearize Improve.Bit.Canonical

variable {m : ℕ} {R G T : Type} [Ring R] [Group G] [Group T]

def x (i j : Fin m) (r : R) : St m R :=
  PresentedGroup.mk (steinbergRelations m R) (root i j r)

def system (R : Type) [Ring R] (hm : 4 ≤ m) : Improve.Bit.System m R (St m R) where
  rank := hm
  x := x
  root_add := by
    intro i j hij r s
    have h : root i j (r+s) * (root i j r * root i j s)⁻¹ ∈ steinbergRelations m R :=
      .inl ⟨i,j,r,s,hij,rfl⟩
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem h).trans (map_mul _ _ _)
  disjoint := by
    intro i j k l hij hkl hil hjk r s
    have h : root i j r * root k l s * (root k l s * root i j r)⁻¹ ∈ steinbergRelations m R :=
      .inr (.inl ⟨i,j,k,l,r,s,hij,hkl,hil,hjk,rfl⟩)
    simpa only [x,map_mul] using PresentedGroup.mk_eq_mk_of_mul_inv_mem h
  chain := by
    intro i j k hij hjk hik r s
    have h : root i j r * root j k s * (root i k (r*s) * (root j k s * root i j r))⁻¹ ∈
        steinbergRelations m R := .inr (.inr ⟨i,j,k,r,s,hij,hjk,hik,rfl⟩)
    simpa only [x,map_mul] using PresentedGroup.mk_eq_mk_of_mul_inv_mem h

def push (L : Improve.Bit.System m R G) (f : G →* T) : Improve.Bit.System m R T where
  rank := L.rank
  x i j r := f (L.x i j r)
  root_add ij r s := by rw [L.root_add ij,map_mul]
  disjoint ij kl il jk r s := by rw [← map_mul, L.disjoint ij kl il jk, map_mul]
  chain ij jk ik r s := by rw [← map_mul,L.chain ij jk ik,map_mul,map_mul]

theorem extend (L : Improve.Bit.System m R G) :
    ∃ φ : St m R →* G, ∀ i j, i ≠ j → ∀ r, φ (x i j r) = L.x i j r := by
  let a : Off m × R → G := fun p => L.x p.1.val.1 p.1.val.2 p.2
  have ha (i j : Fin m) (h : i ≠ j) (r : R) :
      FreeGroup.lift a (root i j r) = L.x i j r := by simp [root,h,a]
  have good : ∀ w ∈ steinbergRelations m R, FreeGroup.lift a w = 1 := by
    rintro w (⟨i,j,r,s,ij,rfl⟩ | ⟨i,j,k,l,r,s,ij,kl,il,jk,rfl⟩ |
      ⟨i,j,k,r,s,ij,jk,ik,rfl⟩)
    · simp only [map_mul,map_inv,ha _ _ ij,L.root_add ij,mul_inv_cancel]
    · simp only [map_mul,map_inv,ha _ _ ij,ha _ _ kl,mul_inv_eq_one]
      exact L.disjoint ij kl il jk r s
    · simp only [map_mul,map_inv,ha _ _ ij,ha _ _ jk,ha _ _ ik,mul_inv_eq_one]
      exact L.chain ij jk ik r s
  refine ⟨PresentedGroup.toGroup good,fun i j ij r => ?_⟩
  rw [x,root,dif_pos ij]
  exact PresentedGroup.toGroup.of good

theorem spare (hm : 4 ≤ m) (i j k : Fin m) :
    ∃ t : Fin m, t ≠ i ∧ t ≠ j ∧ t ≠ k := by
  have h : ({i,j,k} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h₁ := Finset.card_insert_le i ({j,k} : Finset (Fin m))
    have h₂ := Finset.card_insert_le j ({k} : Finset (Fin m))
    rw [Finset.card_singleton] at h₂
    omega
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨t,by simpa using ht⟩

def index (hm : 4 ≤ m) : Index m where
  base := ⟨0,by omega⟩
  pick i := (spare hm i i i).choose
  ne i := (spare hm i i i).choose_spec.1.symm

lemma zero (L : Improve.Bit.System m R G) {i j} (ij : i ≠ j) : L.x i j 0 = 1 := by
  have h := L.root_add ij 0 0
  rw [zero_add] at h
  exact (mul_left_cancel (show L.x i j 0 * 1 = L.x i j 0 * L.x i j 0 by rw [mul_one]; exact h)).symm

lemma comm (L : Improve.Bit.System m R G) {i j k : Fin m} (ij : i ≠ j)
    (jk : j ≠ k) (ik : i ≠ k) (s t : R) :
    L.x i k (s*t) = (L.x i j s * L.x j k t) * (L.x j k t * L.x i j s)⁻¹ := by
  rw [L.chain ij jk ik,mul_inv_cancel_right]

variable {S O : Type} (eqs : O → List S × Option (List S))

def letter (m : ℕ) (s : Letter m S) : St m (Presented eqs) :=
  x s.1.val.1 s.1.val.2 (coeff eqs s.2)

theorem all_roots {L : Improve.Bit.System m (Presented eqs) G}
    (P : Subgroup G) (ok : Fin m → Prop)
    (sp : ∀ i k, ∃ j : Fin m, j ≠ i ∧ j ≠ k ∧ ok j)
    (letters : ∀ i j : Fin m, i ≠ j → ok j → ∀ s, L.x i j (coeff eqs s) ∈ P) :
    ∀ r i j, i ≠ j → ok j → L.x i j r ∈ P := by
  apply Improve.Bit.generators
  · intro i j hij _
    rw [zero L hij]
    exact P.one_mem
  · exact fun i j hij h => letters i j hij h none
  · exact fun s i j hij h => letters i j hij h (some s)
  · intro r s hr hs i j hij h
    rw [L.root_add hij]
    exact P.mul_mem (hr i j hij h) (hs i j hij h)
  · intro r s hr hs i k hik h
    obtain ⟨j,hji,hjk,hj⟩ := sp i k
    rw [comm L hji.symm hjk hik]
    have a := hr i j hji.symm hj
    have b := hs j k hjk h
    exact P.mul_mem (P.mul_mem a b) (P.inv_mem (P.mul_mem b a))

theorem generates (hm : 4 ≤ m) :
    Subgroup.closure (Set.range (letter eqs m)) = ⊤ := by
  let P := Subgroup.closure (Set.range (letter eqs m))
  have h := all_roots eqs (L := system (Presented eqs) hm) P (fun _ => True)
    (fun i j => by
      obtain ⟨t,a,b,_⟩ := spare hm i j j
      exact ⟨t,a,b,trivial⟩)
    (fun i j ij _ s => Subgroup.subset_closure ⟨(off ij,s),rfl⟩)
  apply top_unique
  intro g _
  apply PresentedGroup.generated_by _ P _ g
  rintro ⟨⟨⟨i,j⟩,ij⟩,r⟩
  have hr : x i j r ∈ P := h r i j ij trivial
  unfold x root at hr
  rw [dif_pos ij] at hr
  exact hr

end FiniteModules.Roots
