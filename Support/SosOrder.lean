import Support.SosCone

/-! Comparison in the finite sum-of-squares cone. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate Finset
variable {G : Type} [Group G] {x y z w : GA G} {a b : ℝ}

def Below (x y : GA G) := Pos (y - x)
scoped infix:50 " ≼ₛ " => RootSOS.Below

lemma Below.refl (x : GA G) : x ≼ₛ x := by rw [Below,sub_self]; exact pos_zero
lemma Below.of_eq (e : x = y) : x ≼ₛ y := by rw [e]; exact .refl _
lemma Below.trans (a : x ≼ₛ y) (b : y ≼ₛ z) : x ≼ₛ z := by
  unfold Below at *
  simpa only [sub_add_sub_cancel] using b.add a
lemma Below.add (a : x ≼ₛ y) (b : z ≼ₛ w) : x+z ≼ₛ y+w := by
  unfold Below at *
  convert a.add b using 1
  abel
lemma Below.smul (h : x ≼ₛ y) (a₀ : 0 ≤ a) : a • x ≼ₛ a • y := by
  unfold Below at *
  rw [← smul_sub]; exact h.smul a₀
lemma Below.unsmul (a₀ : 0 < a) (h : a • x ≼ₛ a • y) : x ≼ₛ y := by
  unfold Below at *
  apply Pos.unsmul a₀
  rw [smul_sub]; exact h
lemma Pos.mono (h : Pos x) (ab : a ≤ b) : a • x ≼ₛ b • x := by
  rw [Below,← sub_smul]
  exact h.smul (sub_nonneg.mpr ab)
lemma Below.conj (h : x ≼ₛ y) (z : GA G) : adj z * x * z ≼ₛ adj z * y * z := by
  unfold Below at *
  simpa only [mul_sub,sub_mul] using h.conj z
lemma Below.pos (h : x ≼ₛ y) (a : Pos x) : Pos y := by
  unfold Below at h
  simpa using h.add a

lemma sum_below {I : Type} [Fintype I] (u v : I → GA G) (h : ∀ i, u i ≼ₛ v i) :
    (∑ i, u i) ≼ₛ (∑ i, v i) := by
  rw [Below,← Finset.sum_sub_distrib]
  exact pos_sum _ h

def sqr (x : GA G) := adj x*x
lemma sqr_pos (x : GA G) : Pos (sqr x) := square x

lemma cs {I : Type} [Fintype I] (u : I → GA G) :
    sqr (∑ i, u i) ≼ₛ (Fintype.card I : ℝ) • ∑ i, sqr (u i) := by
  apply Below.unsmul (by norm_num : (0:ℝ) < 2)
  unfold Below
  have a := pos_sum _ (fun i => pos_sum _ (fun j => sqr_pos (u i - u j)))
  simp only [sqr,adj_sub,sub_mul,mul_sub,sum_sub_distrib,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum,← Finset.mul_sum,← Finset.sum_mul,
    ← adj_sum] at a
  convert a using 1
  simp only [sqr]
  module

end RootSOS
