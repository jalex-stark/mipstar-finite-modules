import FiniteModules.PolyKit
import FiniteModules.Short

/-! The balanced words are printed in polynomial time. -/
noncomputable section
namespace FiniteModules.Poly
open MIPStar.Machine hiding step
open Balanced Blocks Spelling Sec4.Characters

variable {α : Type} [DEnc α]

lemma append_size {X : Type} [DEnc X] (l k : List X) : dsize (l++k) ≤ dsize l + dsize k := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.cons_append,dsize_listCons,dsize_listCons]; omega

lemma comm_size {I : Type} [DEnc I] (u v : Text I) :
    dsize (Spelling.comm u v) ≤ 2*(dsize u+dsize v) := by
  unfold Spelling.comm
  have h₁ := append_size (u++v++u) v
  have h₂ := append_size (u++v) u
  have h₃ := append_size u v
  omega

theorem comm_poly {I : Type} [DEnc I] {x y : α → Text I} (hx : PolyTime x) (hy : PolyTime y) :
    PolyTime fun t => Spelling.comm (x t) (y t) :=
  ((hx.listAppend hy).listAppend hx).listAppend hy

variable {m : ℕ} {S F : Type} [Field F] [DEnc (H m S F)]

omit [Field F] in
lemma cell_size (x : Cell m S F) (i j : Fin 3) : dsize (x i j) ≤ dsize x := by
  have h (y : Fin 3 → Script m S F) (j : Fin 3) : dsize (y j) ≤ dsize y := by
    rw [vec_size,dsize_pair,dsize_pair]
    fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> omega
  refine (h (x i) j).trans ?_
  rw [vec_size x,dsize_pair,dsize_pair]
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> omega

omit [Field F] in
lemma cell_bound (x : Cell m S F) (B : ℕ) (h : ∀ i j, dsize (x i j) ≤ B) :
    dsize x ≤ 9*B+8 := by
  have g (i) : dsize (x i) ≤ 3*B+2 := by
    rw [vec_size,dsize_pair,dsize_pair]
    have := h i 0; have := h i 1; have := h i 2
    omega
  rw [vec_size,dsize_pair,dsize_pair]
  have := g 0; have := g 1; have := g 2
  omega

omit [Field F] in
lemma join_size (x y : Cell m S F) : dsize (join x y) ≤ 26*(dsize x+dsize y) := by
  have h := cell_bound (join x y) (2*(dsize x+dsize y)) fun i j =>
    (comm_size _ _).trans (by
      have := cell_size x i (third i j)
      have := cell_size y (third i j) j
      omega)
  have : 0 < dsize x := Dat.size_pos _
  omega

omit [Field F] in
theorem join_poly : PolyTime₂ (join (m := m) (S := S) (F := F)) := by
  refine vector fun i => vector fun j => ?_
  exact comm_poly (entry (entry PolyTime.fst i) (third i j)) (entry (entry PolyTime.snd (third i j)) j)

omit [DEnc (H m S F)] in
lemma rounds_all (k : ℕ) (w : List S) :
    ∀ x ∈ rounds join k (w.map (letter (m := m) (F := F))), Short (136*(w.length+1)^2) x := by
  let n := Nat.clog 2 w.length
  have h₁ : w.length ≤ 2^n := Nat.le_pow_clog (by decide) _
  have h₂ : 2^n ≤ 2*(w.length+1) := by
    rcases Nat.lt_or_ge 1 w.length with h | h
    · have := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
      have hp : 0 < n := Nat.clog_pos (by decide) h
      have : 2^n = 2*2^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hp]
      have : 2^(n-1) < w.length := by simpa [n,Nat.pred_eq_sub_one] using ‹2^_ < w.length›
      omega
    · have : n = 0 := Nat.clog_of_right_le_one h 2
      rw [this]; omega
  have h₃ (k : ℕ) (hk : k ≤ n) : 34*4^k ≤ 136*(w.length+1)^2 := by
    have e : (4:ℕ)^n = 2^n*2^n := by rw [← mul_pow]; norm_num
    have : (4:ℕ)^k ≤ 4^n := Nat.pow_le_pow_right (by decide) hk
    nlinarith [Nat.mul_le_mul h₂ h₂]
  intro x hx i j
  rcases le_total k n with h | h
  · exact (rounds_short k w x hx i j).trans (h₃ k h)
  · rw [rounds_stable join h _ (by simpa using h₁)] at hx
    exact (rounds_short n w x hx i j).trans (h₃ n le_rfl)

lemma rounds_count {X : Type} (f : X → X → X) (k : ℕ) (l : List X) :
    (rounds f k l).length ≤ l.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [rounds_succ]
    have := pair_length f (rounds f k l)
    rcases Nat.eq_zero_or_pos (rounds f k l).length with h | h <;> omega

variable [Finite S] [DEnc S] [Finite (H m S F)]

theorem mid_poly : PolyTime (Balanced.mid (F := F) (m := m) (S := S)) := by
  have hp : PolyTime (pair (join (m := m) (S := S) (F := F))) := pair_poly join_poly join_size
  have hr : PolyTime fun w : List S => rounds join w.length (w.map (letter (m := m) (F := F))) := by
    refine PolyTime.iterate (n := fun w : List S => w)
      (init := fun w => w.map (letter (m := m) (F := F)))
      (step := fun p => pair join p.2) PolyTime.id
      (PolyTime.listMap PolyTime.id ((fixed letter).comp PolyTime.snd))
      (hp.comp PolyTime.snd) ?_
    obtain ⟨c,hc⟩ := word_size (X := H m S F ⊕ H m S F)
    have b : PolyBound fun w : List S =>
        dsize w*((9*(c*(136*(dsize w+1)^2)+1)+8)+1)+1 :=
      (PolyBound.dsize.mul (((((PolyBound.const 9).mul
        (((PolyBound.const c).mul ((PolyBound.const 136).mul
          ((PolyBound.dsize.add (PolyBound.const 1)).pow 2))).add (PolyBound.const 1))).add
        (PolyBound.const 8)).add (PolyBound.const 1)))).add (PolyBound.const 1)
    obtain ⟨C,hC⟩ := b
    refine ⟨C,fun w i _ => le_trans ?_ (hC w)⟩
    change dsize (rounds join i (w.map (letter (m := m) (F := F)))) ≤ _
    have hl : w.length ≤ dsize w := (length_lt_dsize w).le
    refine (list_size _ (9*(c*(136*(dsize w+1)^2)+1)+8) fun x hx => ?_).trans ?_
    · refine cell_bound x _ fun i j => (hc _).trans ?_
      have h := rounds_all _ _ x hx i j
      gcongr
      exact h.trans (by gcongr)
    · exact Nat.succ_le_succ (Nat.mul_le_mul_right _
        ((rounds_count _ _ _).trans (by simpa using hl)))
  exact entry (entry (hr.listHeadD (PolyTime.const Balanced.unit)) 2) 0

theorem spell_poly (v : V m) : PolyTime fun w : List S => Balanced.spell (F := F) w v := by
  unfold Balanced.spell
  induction List.finRange m with
  | nil => exact PolyTime.const []
  | cons i l ih =>
    simp only [List.flatMap_cons]
    by_cases hi : v i = 0
    · simp only [if_pos hi,List.nil_append]; exact ih
    · simp only [if_neg hi]
      exact (comm_poly (comm_poly (comm_poly (PolyTime.const _) mid_poly)
        (PolyTime.const _)) (PolyTime.const _)).listAppend ih

end FiniteModules.Poly
