import FiniteModules.Rows
import FiniteModules.Systems

/-! A primitive recursive game for arbitrary lists of signed equations.
The size includes the padded side length, number of equations, and the
expanded word bound. Every individual test is then controlled at once. -/
noncomputable section
namespace FiniteModules.Packet
open Sec7.Smooth Filter Wire Published MIPStar
variable {L : Type} [Fintype L] (l : File L)

def verify := Grid.game (bans l)
def volume := Grid.size (bans l) + (width l + 1) + (full l).length

theorem verifyPR : Primrec (@verify L _) := Grid.gamePR.comp bansPR
theorem volumePR : Primrec (@volume L _) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Grid.sizePR.comp bansPR)
    (Primrec.succ.comp widthPR)) (Primrec.list_length.comp fullPR)

theorem complete {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    (u : L → Mat N) (h : Satisfies l u 0) : Perfect (verify l) := by
  obtain ⟨n,fn,dn,_,s,hs⟩ := yes l u h
  letI : Nonempty (Ask (equations l)) := ⟨.inl root⟩
  exact Comparison.extend (exact_table l) (address_inj l) (ticket_pos l) s hs

theorem decode {r : ℕ} (hr : Decoder.Good r) {k : ℕ} (hk : volume l ≤ k)
    {d e : ℕ} (s : Strategy (verify l) d e) :
    ∃ (n : ℕ) (u : L → Mat (Fin n)) (a z : ℝ), 0 < n ∧ 0 ≤ a ∧ 0 ≤ z ∧
      a ≤ (Fintype.card Joint.A : ℝ)^2 * ((k:ℝ)^2 * loss (C:=verify l) s) ∧
      Satisfies l u ((k:ℝ)^3 * z) ∧
      ∀ K : ℕ, r+2 ≤ K → 1 / (K:ℝ)^(r+1) * (z - 1 / (K:ℝ)) ≤
        16 * Play.penalty Joint.A a := by
  let P := Tensor.pull (Comparison.number (bans l) (address l)) Template.labels s
  let G := Words.compile (read l) (law l)
  obtain ⟨n,hn,u,z,hz,low,budget⟩ := Decoder.signed hr (read l) (law l) P (width l) (fits l)
  have sat := each l u low
  refine ⟨n,Chain.mat u,P.loss G,z,hn,(Play.State.valid G P).1,hz,?_,⟨sat.1,?_⟩,budget⟩
  · have hg : (Grid.size (bans l) : ℝ) ≤ k := by
      exact_mod_cast (show Grid.size (bans l) ≤ k by unfold volume at hk; omega)
    have nn : 0 ≤ loss (C:=verify l) s :=
      sub_nonneg.mpr ((verify l).toGame.winProb_le_one s.corr_isProb)
    exact (Comparison.restrict (exact_table l) s).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg _) nn) (by positivity))
  · intro x hx
    apply (sat.2 x hx).trans
    have hl : ((full l).length:ℝ) ≤ k := by
      exact_mod_cast (show (full l).length ≤ k by unfold volume at hk; omega)
    have hw : (width l:ℝ)+1 ≤ k := by
      exact_mod_cast (show width l + 1 ≤ k by unfold volume at hk; omega)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hz
    rw [show (k:ℝ)^3 = (k:ℝ) * (k:ℝ)^2 by ring]
    exact mul_le_mul hl (pow_le_pow_left₀ (by positivity) hw _) (by positivity) (by positivity)

theorem extract {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (p : ℕ → File L) (h : ∀ i, volume (p i) ≤ k i)
    {d e : ℕ → ℕ} (s : ∀ i, Strategy (verify (p i)) (d i) (e i))
    (low : Rapid atTop k (fun i => loss (C:=verify (p i)) (s i))) :
    ∃ (n : ℕ → ℕ) (u : ∀ i, L → Mat (Fin (n i))) (δ : ℕ → ℝ),
      (∀ i, 0 < n i) ∧ (∀ i, 0 ≤ δ i) ∧ Rapid atTop k δ ∧
      ∀ i, Satisfies (p i) (u i) (δ i) := by
  obtain ⟨r,hr⟩ := Decoder.exponent
  choose n u a z hn ha hz upper sat budget using fun i => decode (p i) hr (h i) (s i)
  have ra : Rapid atTop k a :=
    ((low.times_pow 2).const_mul ((Fintype.card Joint.A : ℝ)^2)).of_le ha upper
  have rz := Power.average hk (Decoder.penalty ra) hz r budget
  exact ⟨n,u,_,hn,fun i => mul_nonneg (by positivity) (hz i),rz.times_pow 3,sat⟩

end FiniteModules.Packet
