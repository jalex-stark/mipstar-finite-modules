import Support.SosOrder

/-! Quantitative smoothing entirely in the algebraic cone.
A polynomial number of lazy steps suffices, with no limits. -/
noncomputable section
namespace RootSOS
open Sec7.Certificate Finset
variable {G : Type} [Group G] {e : GA G} {κ : ℝ}

structure Gap (e : GA G) (κ : ℝ) : Prop where
  self : adj e = e
  pos : Pos e
  top : Pos (1-e)
  lower : κ • e ≼ₛ e*e
  rate : 0 ≤ κ

def heat (e : GA G) (n : ℕ) := (1-e)^n
def remnant (e : GA G) (n : ℕ) := adj (heat e n) * e * heat e n

lemma Gap.step (h : Gap e κ) (n : ℕ) :
    remnant e (n+1) + sqr (e*heat e n) ≼ₛ remnant e n := by
  have a := (h.top.conj e).conj (heat e n)
  unfold Below remnant sqr heat
  rw [pow_succ',adj_mul,adj_mul,adj_sub,adj_one,h.self]
  rw [h.self,heat] at a
  convert a using 1
  noncomm_ring

lemma Gap.dissipate (h : Gap e κ) (n : ℕ) :
    κ • remnant e n ≼ₛ sqr (e*heat e n) := by
  have a := h.lower.conj (heat e n)
  rw [mul_smul_comm,smul_mul_assoc] at a
  rw [sqr,adj_mul,h.self]
  simpa only [remnant,mul_assoc] using a

lemma Gap.decrease (h : Gap e κ) (n : ℕ) : remnant e (n+1) ≼ₛ remnant e n := by
  apply Below.trans _ (h.step n)
  rw [Below,add_sub_cancel_left]
  exact sqr_pos _

lemma Gap.less (h : Gap e κ) (n : ℕ) : remnant e n ≼ₛ e := by
  induction n with
  | zero => apply Below.of_eq; simp [remnant,heat]
  | succ n ih => exact (h.decrease n).trans ih

lemma Gap.smooth (h : Gap e κ) (n : ℕ) : (1+(n:ℝ)*κ) • remnant e n ≼ₛ e := by
  induction n with
  | zero => simpa using h.less 0
  | succ n ih =>
    have a := ((Below.refl _).add (h.dissipate n)).trans (h.step n)
    have b := (h.decrease n).smul (show 0 ≤ n*κ from mul_nonneg (by positivity) h.rate)
    have c := (h.decrease n).smul h.rate
    have d := ((((Below.refl _).add c).trans a).add b)
    apply Below.trans _ ih
    unfold Below at d ⊢
    convert d using 1
    rw [Nat.cast_add,Nat.cast_one]; module

lemma mass_sum (e : GA G) (n : ℕ) : (∑ i : Fin n, e*heat e i.val) = 1-heat e n := by
  induction n with
  | zero => simp [heat]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    simp only [heat,pow_succ']
    noncomm_ring

lemma Gap.square_bound (h : Gap e κ) (n : ℕ) : sqr (1-heat e n) ≼ₛ ((n:ℝ)*n) • e := by
  have line (i : Fin n) : sqr (e*heat e i.val) ≼ₛ e := by
    apply Below.trans _ ((h.step i.val).trans (h.less i.val))
    rw [Below,add_sub_cancel_right]
    exact h.pos.conj _
  have b := sum_below _ _ line
  rw [sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ] at b
  rw [← mass_sum,← smul_smul]
  apply Below.trans (cs _)
  rw [Fintype.card_fin]
  exact b.smul (by positivity)

end RootSOS
