import Support.SosHeat

/-! A change of generating set, with explicit constants, without
assuming that the two Laplacians commute. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate
variable {G : Type} [Group G] {d e : GA G} {κ a b s : ℝ}

lemma Gap.decay (h : Gap e κ) (hd : Pos d)
    (de : d ≼ₛ a • e) (ed : e ≼ₛ b • d) (ha : 0 ≤ a)
    (n : ℕ) (large : 2*a*b ≤ 1+(n:ℝ)*κ) :
    adj (heat e n)*d*heat e n ≼ₛ (1/2:ℝ) • d := by
  have p : 0 < 1+(n:ℝ)*κ := by
    have := h.rate
    positivity
  have c := de.conj (heat e n)
  rw [mul_smul_comm,smul_mul_assoc] at c
  apply Below.trans c
  apply Below.unsmul p
  rw [smul_comm (1+(n:ℝ)*κ)]
  apply Below.trans (((h.smooth n).trans ed).smul ha)
  rw [smul_smul,smul_smul]
  exact hd.mono (by linarith only [large])

lemma improve (hd : Pos d) (self : adj d=d) (p : GA G)
    (low : adj p*d*p ≼ₛ (1/2:ℝ) • d)
    (cost : sqr (1-p) ≼ₛ b • d) (hs : 0 ≤ s) (small : 4*s*b ≤ 1) :
    (s/4) • d ≼ₛ d*d := by
  have z := sqr_pos (d-s • (1-p))
  have extra := hd.conj (1-p)
  have spare := hd.smul (show 0 ≤ s/4 - s*s*b by
    linarith only [mul_le_mul_of_nonneg_left small hs])
  unfold Below at low cost ⊢
  have all := (((z.add (low.smul hs)).add (extra.smul hs)).add
    (cost.smul (mul_self_nonneg s))).add spare
  convert all using 1
  simp only [sqr,adj_sub,adj_one,adj_smul,self,sub_mul,mul_sub,mul_one,one_mul,
    smul_mul_assoc,mul_smul_comm,smul_sub,mul_assoc]
  module

def changeRate (n : ℕ) (b : ℝ) := (4*((n:ℝ)*n*b+1))⁻¹
lemma changeRate_pos (n : ℕ) (hb : 0 ≤ b) : 0 < changeRate n b := by
  unfold changeRate; positivity

theorem Gap.change (h : Gap e κ) (hd : Pos d) (self : adj d = d)
    (de : d ≼ₛ a • e) (ed : e ≼ₛ b • d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) (large : 2*a*b ≤ 1+(n:ℝ)*κ) :
    (changeRate n b/4) • d ≼ₛ d*d := by
  have c := (h.square_bound n).trans (ed.smul (by positivity))
  rw [smul_smul] at c
  refine improve hd self (heat e n) (h.decay hd de ed ha n large) c
    (changeRate_pos n hb).le ?_
  unfold changeRate
  field_simp
  linarith

end RootSOS
