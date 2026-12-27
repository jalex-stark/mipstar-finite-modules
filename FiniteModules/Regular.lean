import FiniteModules.Published
import Support.Sec7.Trace

/-! The finite left regular representation and the external sign flip. -/
noncomputable section
namespace FiniteModules.LeftRegular
open Sec7 Matrix Published

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def rep : G →* Mat G where
  toFun g := of fun i j => if i = g*j then 1 else 0
  map_one' := by ext i j; simp [one_apply]
  map_mul' := by
    intro a b
    ext i j
    simp only [mul_apply,of_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,mul_assoc]

lemma adj (g : G) : star (rep g) = rep g⁻¹ := by
  ext i j
  change star (if j = g*i then (1:ℂ) else 0) = (if i = g⁻¹*j then 1 else 0)
  simp [eq_inv_mul_iff_mul_eq,eq_comm]

lemma unitary (g : G) : Un (rep g) :=
  ⟨by rw [adj,← map_mul,inv_mul_cancel,map_one],by rw [adj,← map_mul,mul_inv_cancel,map_one]⟩

def phase (g i : G) : ℂ :=
  if Fintype.equivFin G i < Fintype.equivFin G (g*i) then 1 else -1

omit [DecidableEq G] in
lemma sq (g i : G) : phase g i * phase g i = 1 := by
  unfold phase
  split <;> simp

omit [DecidableEq G] in
lemma opposite (g : G) (h : g ≠ 1) (hg : g*g = 1) (i : G) :
    phase g (g*i) = -phase g i := by
  have hn : Fintype.equivFin G i ≠ Fintype.equivFin G (g*i) := by
    intro he
    exact h (mul_right_cancel (show g*i = 1*i by
      rw [one_mul]; exact ((Fintype.equivFin G).injective he).symm))
  simp only [phase,← mul_assoc,hg,one_mul]
  rcases hn.lt_or_gt with h' | h'
  · rw [if_pos h',if_neg h'.not_gt]
  · rw [if_pos h',if_neg h'.not_gt,neg_neg]

def flip (g : G) : Mat G := diagonal (phase g)

lemma hermitian (g : G) : star (flip g) = flip g := by
  ext i j
  rw [star_eq_conjTranspose,conjTranspose_apply]
  by_cases ij : i = j
  · subst j
    rw [flip,diagonal_apply_eq,phase]
    split <;> simp
  · simp [flip,ij,Ne.symm ij]

lemma square (g : G) : flip g * flip g = 1 := by
  ext i j
  rw [flip,diagonal_mul,one_apply]
  by_cases ij : i = j
  · subst j; rw [diagonal_apply_eq,sq,if_pos rfl]
  · simp [ij]

lemma flip_unitary (g : G) : Un (flip g) :=
  ⟨by rw [hermitian,square],by rw [hermitian,square]⟩

theorem anti (g : G) (h : g ≠ 1) (hg : g*g = 1) :
    flip g * rep g * star (flip g) = -rep g := by
  rw [hermitian]
  ext i j
  rw [flip,mul_diagonal,diagonal_mul,neg_apply]
  change phase g i * (if i = g*j then (1:ℂ) else 0) * phase g j =
    -(if i = g*j then 1 else 0)
  by_cases hi : i = g*j
  · rw [if_pos hi,mul_one,hi,opposite g h hg,neg_mul,sq]
  · simp [hi]

end FiniteModules.LeftRegular
