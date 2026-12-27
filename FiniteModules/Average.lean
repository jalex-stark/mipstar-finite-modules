import FiniteModules.Heis
import FiniteModules.Cubic

/-! Averaging with multiplicity. None of the axis or center maps is
required to be injective. -/
noncomputable section
namespace FiniteModules.Heis
open Finset

variable {G F : Type} [Group G] [Field F] [Fintype F] {U V Z : F → G}

def avg (U : F → G) : GA G :=
  (Fintype.card F : ℝ)⁻¹ • ∑ a, atom (U a)

lemma Additive.symm (hu : Additive U) : dag (avg U) = avg U := by
  simp only [avg,map_smul,map_sum,dag_atom,← hu.neg]
  exact congrArg (fun a : GA G => (Fintype.card F : ℝ)⁻¹ • a)
    (Equiv.sum_comp (Equiv.neg F) (fun a => atom (U a)))

lemma Additive.left (hu : Additive U) (a : F) : atom (U a) * avg U = avg U := by
  simp only [avg,mul_smul_comm,mul_sum,atom_mul,← hu _ _]
  exact congrArg (fun a : GA G => (Fintype.card F : ℝ)⁻¹ • a)
    (Equiv.sum_comp (Equiv.addLeft a) (fun t => atom (U t)))

lemma Additive.right (hu : Additive U) (a : F) : avg U * atom (U a) = avg U := by
  simp only [avg,smul_mul_assoc,sum_mul,atom_mul,← hu _ _]
  exact congrArg (fun a : GA G => (Fintype.card F : ℝ)⁻¹ • a)
    (Equiv.sum_comp (Equiv.addRight a) (fun t => atom (U t)))

theorem Additive.proj (hu : Additive U) : Proj (avg U) := by
  refine ⟨hu.symm,?_⟩
  conv_lhs => lhs; unfold avg
  rw [smul_mul_assoc,sum_mul]
  simp only [hu.left,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (show (Fintype.card F : ℝ) ≠ 0 by positivity),one_smul]

omit [Field F] in
lemma avg_comm (h : ∀ a b, U a * V b = V b * U a) : avg U * avg V = avg V * avg U := by
  simp only [avg,smul_mul_assoc,mul_smul_comm,sum_mul,mul_sum,atom_mul,h]
  simp only [← Finset.smul_sum]
  rw [sum_comm]

lemma Pair.central (h : Pair U V Z) : avg Z * (avg U * avg V) = avg Z * (avg V * avg U) := by
  have he (a b : F) : avg Z * (atom (U a) * atom (V b)) = avg Z * (atom (V b) * atom (U a)) := by
    rw [atom_mul,h.law,← atom_mul,← mul_assoc,h.add.right,atom_mul]
  conv_lhs => rhs; unfold avg
  conv_rhs => rhs; unfold avg
  simp only [smul_mul_assoc,mul_smul_comm,sum_mul,mul_sum,he]
  simp only [← Finset.smul_sum]
  rw [sum_comm]

lemma Pair.slice (h : Pair U V Z) (hu : Additive U) (b : F) (hb : b ≠ 0) :
    avg U * atom (V b) * avg U = avg Z * (atom (V b) * avg U) := by
  have he (a) : atom (U a) * atom (V b) * avg U =
      atom (Z (a*b)) * (atom (V b) * avg U) := by
    rw [atom_mul,h.law,← atom_mul,← atom_mul,mul_assoc,mul_assoc,hu.left]
  conv_lhs => lhs; lhs; unfold avg
  conv_rhs => lhs; unfold avg
  rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,sum_mul,sum_mul,sum_mul]
  simp only [he]
  exact congrArg (fun a : GA G => (Fintype.card F : ℝ)⁻¹ • a)
    (Equiv.sum_comp (Equiv.mulRight₀ b hb) (fun a => atom (Z a) * (atom (V b) * avg U)))

theorem Pair.triple (h : Pair U V Z) (hu : Additive U) (hv : Additive V) :
    avg U * avg V * avg U = avg Z * (avg U * avg V) +
      (Fintype.card F : ℝ)⁻¹ • ((1 - avg Z)*avg U) := by
  classical
  rw [h.central,add_comm,← sub_eq_iff_eq_add]
  have he (b : F) : avg U * atom (V b) * avg U - avg Z * (atom (V b) * avg U) =
      if b = 0 then (1-avg Z)*avg U else 0 := by
    by_cases hb : b = 0
    · rw [hb,hv.zero,atom_one,mul_one,one_mul,hu.proj.idem,if_pos rfl,sub_mul,one_mul]
    · rw [h.slice hu b hb,sub_self,if_neg hb]
  conv_lhs =>
    lhs; lhs; rhs; unfold avg
  conv_lhs =>
    rhs; rhs; lhs; unfold avg
  rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_sub,
    mul_sum,sum_mul,sum_mul,mul_sum,← sum_sub_distrib]
  simp only [he,sum_ite_eq',mem_univ,if_true]

end FiniteModules.Heis
