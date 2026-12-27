import LeanMipstar.Machine.Poly.Data

/-!
# Folding over a list: the loop primitive

`foldProg pl pi ps` computes `a ↦ (l a).foldl (fun s g => step (a, (s, g))) (init a)` from
witnesses `pl`, `pi`, `ps` for `l`, `init`, `step`. Register layout during the loop:
`2` holds the input `a`, `3` the rest of the list, `4` the current state; `1`, `5` are glue
scratch, and the step witness runs shifted to register `6`.
-/

namespace MIPStar

namespace Machine

open Function Prog

namespace Prog

/-- One pass of the fold loop: pop the list tag in register `3`; on `cons g rest`, build
`(a, (s, g))` in register `6`, run the step witness there and put the result back in `4`. -/
def foldBody (ps : Prog) : Prog :=
  case 3 skip (pop 3) (pop 3 ;; treeMove 3 6 1 5 ;; move 4 6 1 ;; push 6 true ;; copy 2 6 1 ;;
    push 6 true ;; ps.rename (· + 6) ;; move 6 4 1)

/-- The fold program: compute the list and the initial state, then loop. -/
def foldProg (pl pi ps : Prog) : Prog :=
  ((copy 0 6 1 ;; pl.rename (· + 6)) ;; move 6 3 1) ;;
    ((copy 0 6 1 ;; pi.rename (· + 6)) ;; move 6 4 1) ;;
    move 0 2 1 ;; loop 3 (foldBody ps) ;; move 4 0 1 ;; clear 2

end Prog

section fold

variable {α γ δ : Type*} [DEnc α] [DEnc γ] [DEnc δ]

/-- Cost of one pass of the fold loop. -/
def foldIterCost (Ts : α × (δ × γ) → ℕ) (step : α × (δ × γ) → δ) (a : α) (s : δ)
    (g : γ) : ℕ :=
  Ts (a, (s, g)) + 40 * (dsize a + dsize s + dsize g + dsize (step (a, (s, g)))) + 30

/-- One pass of the fold loop on a `cons`, for abstract register contents. -/
theorem runs_foldBody_cons_aux {ps : Prog} (A S R S2 : List Bool) (d : Dat) (τ : Store) (n : ℕ)
    (h1 : τ 1 = []) (h2 : τ 2 = A) (h3 : τ 3 = true :: (d.ser ++ R)) (h4 : τ 4 = S)
    (h5 : τ 5 = []) (h6 : τ 6 = [])
    (hstep : Runs (ps.rename (· + 6)) (update (update (update τ 3 R) 4 []) 6
      (true :: (A ++ true :: (S ++ d.ser)))) (update (update (update τ 3 R) 4 []) 6 S2) n) :
    Runs (foldBody ps) τ (update (update τ 3 R) 4 S2)
      (n + 13 * (d.size + A.length + S.length + S2.length) + 20) := by
  have e1 : Runs (pop 3) τ (update τ 3 (d.ser ++ R)) 1 :=
    (runs_pop 3 τ).of_eq (by rw [h3]; rfl) le_rfl
  have e2 : Runs (treeMove 3 6 1 5) (update τ 3 (d.ser ++ R)) (update (update τ 3 R) 6 d.ser)
      (13 * d.size + 3) :=
    (runs_treeMove (r := 3) (s := 6) (cnt := 1) (u := 5) (by decide) d R _ (by simp)
      (by simp [h1]) (by simp [h5])).of_eq (by rw [update_idem]; simp [h6]) le_rfl
  have e3 : Runs (move 4 6 1) (update (update τ 3 R) 6 d.ser)
      (update (update (update τ 3 R) 4 []) 6 (S ++ d.ser)) (12 * S.length + 2) :=
    (runs_move (r := 4) (s := 6) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by funext z; simp only [update_apply]; split_ifs <;> simp_all) (by simp [h4])
  have e4 : Runs (push 6 true) (update (update (update τ 3 R) 4 []) 6 (S ++ d.ser))
      (update (update (update τ 3 R) 4 []) 6 (true :: (S ++ d.ser))) 1 :=
    (runs_push 6 true _).of_eq (by rw [update_self, update_idem]) le_rfl
  have e5 : Runs (copy 2 6 1) (update (update (update τ 3 R) 4 []) 6 (true :: (S ++ d.ser)))
      (update (update (update τ 3 R) 4 []) 6 (A ++ true :: (S ++ d.ser)))
      (13 * A.length + 2) :=
    (runs_copy (r := 2) (s := 6) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by simp [h2]) (by simp [h2])
  have e6 : Runs (push 6 true)
      (update (update (update τ 3 R) 4 []) 6 (A ++ true :: (S ++ d.ser)))
      (update (update (update τ 3 R) 4 []) 6 (true :: (A ++ true :: (S ++ d.ser)))) 1 :=
    (runs_push 6 true _).of_eq (by rw [update_self, update_idem]) le_rfl
  have e8 : Runs (move 6 4 1) (update (update (update τ 3 R) 4 []) 6 S2)
      (update (update τ 3 R) 4 S2) (12 * S2.length + 2) :=
    (runs_move (r := 6) (s := 4) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by funext z; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  refine (Runs.caseT (l := d.ser ++ R) h3 (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq
    (hstep.seq e8)))))))).of_eq rfl ?_
  omega

/-- One pass of the fold loop on a `cons`. -/
theorem runs_foldBody_cons {ps : Prog} {step : α × (δ × γ) → δ} {Ts : α × (δ × γ) → ℕ}
    (hs : ProgComputes ps step Ts) (a : α) (s : δ) (g : γ) (R : List Bool) (τ : Store)
    (h1 : τ 1 = []) (h2 : τ 2 = (toDat a).ser) (h3 : τ 3 = true :: ((toDat g).ser ++ R))
    (h4 : τ 4 = (toDat s).ser) (h5 : τ 5 = []) (h6 : τ 6 = [])
    (hsc : ∀ r ∈ ps.regs, r ≠ 0 → τ (r + 6) = []) :
    Runs (foldBody ps) τ (update (update τ 3 R) 4 (toDat (step (a, (s, g)))).ser)
      (foldIterCost Ts step a s g) := by
  have e7 := hs.shift 6 (a, (s, g))
    (update (update (update τ 3 R) 4 []) 6 (toDat (a, (s, g))).ser)
    (by rw [update_self]) (fun r hr hr0 => by
      have := hsc r hr hr0
      simp only [update_apply]; split_ifs <;> first | omega | exact this)
  rw [update_idem] at e7
  simp only [toDat_pair, Dat.ser_cons] at e7
  refine (runs_foldBody_cons_aux _ _ R _ (toDat g) τ _ h1 h2 h3 h4 h5 h6 e7).of_eq rfl ?_
  simp only [foldIterCost, length_ser_toDat]
  have : (toDat g).size = dsize g := rfl
  omega

theorem runs_foldBody_nil (ps : Prog) (τ : Store) (h3 : τ 3 = [false]) :
    Runs (foldBody ps) τ (update τ 3 []) 3 :=
  Runs.caseF (l := []) h3 ((runs_pop 3 τ).of_eq (by rw [h3]; rfl) le_rfl)

/-- **The fold loop.** -/
theorem runs_foldLoop {ps : Prog} {step : α × (δ × γ) → δ} {Ts : α × (δ × γ) → ℕ}
    (hs : ProgComputes ps step Ts) (a : α) (B : Store) (h1 : B 1 = [])
    (h2 : B 2 = (toDat a).ser) (h5 : B 5 = []) (h6 : B 6 = [])
    (hsc : ∀ r ∈ ps.regs, r ≠ 0 → B (r + 6) = []) (K : ℕ) :
    ∀ (l : List γ) (s : δ), (∀ i (hi : i < l.length),
      foldIterCost Ts step a ((l.take i).foldl (fun s g => step (a, (s, g))) s) l[i] ≤ K) →
    Runs (loop 3 (foldBody ps)) (update (update B 3 (toDat l).ser) 4 (toDat s).ser)
      (update (update B 3 []) 4 (toDat (l.foldl (fun s g => step (a, (s, g))) s)).ser)
      (l.length * (K + 2) + 6)
  | [], s, _ => by
    refine (Runs.loopStep (by simp) (runs_foldBody_nil ps _ (by simp))
      (Runs.loopDone (by simp))).of_eq ?_ (by simp)
    funext z; simp only [update_apply]; split_ifs <;> simp_all
  | g :: l, s, hK => by
    have eb := runs_foldBody_cons hs a s g (toDat l).ser
      (update (update B 3 (toDat (g :: l)).ser) 4 (toDat s).ser) (by simp [h1]) (by simp [h2])
      (by simp) (by simp) (by simp [h5]) (by simp [h6]) (fun r hr hr0 => by
        have := hsc r hr hr0
        simp only [update_apply]; split_ifs <;> first | omega | exact this)
    have ih := runs_foldLoop hs a B h1 h2 h5 h6 hsc K l (step (a, (s, g))) fun i hi => by
      have := hK (i + 1) (by simp; omega)
      simpa [List.take_succ_cons] using this
    have h0 := hK 0 (by simp)
    simp only [List.take_zero, List.foldl_nil, List.getElem_cons_zero] at h0
    have eb' := eb.of_eq (σ'' := update (update B 3 (toDat l).ser) 4
      (toDat (step (a, (s, g)))).ser)
      (by funext z; simp only [update_apply]; split_ifs <;> simp_all) h0
    refine (Runs.loopStep (by simp) eb' ih).of_eq rfl ?_
    simp only [List.length_cons]; nlinarith

theorem fold_store_e7 (σ : Store) (X L I : List Bool) (h0 : σ 0 = X) (h2 : σ 2 = []) :
    update (update (update (update σ 3 L) 4 I) 0 []) 2
      (update (update σ 3 L) 4 I 0 ++ update (update σ 3 L) 4 I 2) =
    update (update (update (update σ 0 []) 2 X) 3 L) 4 I := by
  prog_ext

theorem fold_store_e9 (σ : Store) (X R : List Bool) (h4 : σ 4 = []) :
    update (update (update (update (update (update σ 0 []) 2 X) 3 []) 4 R) 4 []) 0
      (update (update (update (update σ 0 []) 2 X) 3 []) 4 R 4 ++
        update (update (update (update σ 0 []) 2 X) 3 []) 4 R 0) =
    update (update (update σ 0 R) 2 X) 3 [] := by
  prog_ext

theorem fold_store_e10 (σ : Store) (X R : List Bool) (h2 : σ 2 = []) (h3 : σ 3 = []) :
    update (update (update (update σ 0 R) 2 X) 3 []) 2 [] = update σ 0 R := by
  prog_ext

/-- Registers of the subprograms, shifted, are registers of `foldProg`. -/
theorem mem_regs_foldProg {pl pi ps : Prog} {r : ℕ} (h : r ∈ pl.regs ∨ r ∈ pi.regs ∨ r ∈ ps.regs) :
    r + 6 ∈ (foldProg pl pi ps).regs := by
  rcases h with h | h | h <;>
  · have := mem_regs_rename (· + 6) h
    simp [foldProg, foldBody, regs, this]

theorem mem_regs_foldProg_small {pl pi ps : Prog} {k : ℕ} (hk0 : k ≠ 0) (hk6 : k ≤ 6) :
    k ∈ (foldProg pl pi ps).regs := by
  have hm : ∀ r s t : ℕ, r ∈ (move r s t).regs ∧ s ∈ (move r s t).regs ∧ t ∈ (move r s t).regs :=
    fun r s t => by simp [move, moveRev, forBits, regs]
  have h5 : (5 : ℕ) ∈ (foldBody ps).regs := by simp [foldBody, treeMove, moveRev, forBits, regs]
  simp only [foldProg, regs, Finset.mem_union, Finset.mem_insert]
  interval_cases k
  · exact absurd rfl hk0
  · exact Or.inl (Or.inr (hm 6 3 1).2.2)
  · exact Or.inr (Or.inr (Or.inl (hm 0 2 1).2.1))
  · exact Or.inl (Or.inr (hm 6 3 1).2.1)
  · exact Or.inr (Or.inl (Or.inr (hm 6 4 1).2.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h5))))
  · exact Or.inl (Or.inr (hm 6 3 1).1)

/-- **Fold, program level.** -/
theorem ProgComputes.foldl {pl pi ps : Prog} {l : α → List γ} {init : α → δ}
    {step : α × (δ × γ) → δ} {Tl Ti : α → ℕ} {Ts : α × (δ × γ) → ℕ} (K : α → ℕ)
    (hl : ProgComputes pl l Tl) (hi : ProgComputes pi init Ti) (hs : ProgComputes ps step Ts)
    (hK : ∀ a i (hi : i < (l a).length), foldIterCost Ts step a
      (((l a).take i).foldl (fun s g => step (a, (s, g))) (init a)) (l a)[i] ≤ K a) :
    ProgComputes (foldProg pl pi ps) (fun a => (l a).foldl (fun s g => step (a, (s, g))) (init a))
      fun a => Tl a + Ti a + (l a).length * (K a + 2) + 50 * (dsize a + dsize (l a) +
        dsize (init a) + dsize ((l a).foldl (fun s g => step (a, (s, g))) (init a))) + 40 := by
  intro x σ h0 hσ
  have hr : ∀ k, k ≠ 0 → k ≤ 6 → σ k = [] := fun k hk0 hk6 => hσ k
    (mem_regs_foldProg_small hk0 hk6) hk0
  have h1 := hr 1 (by decide) (by decide)
  have h2 := hr 2 (by decide) (by decide)
  have h3 := hr 3 (by decide) (by decide)
  have h4 := hr 4 (by decide) (by decide)
  have h5 := hr 5 (by decide) (by decide)
  have h6 := hr 6 (by decide) (by decide)
  clear hr
  have hsh : ∀ p : Prog, (p = pl ∨ p = pi ∨ p = ps) → ∀ τ : Store, (∀ r, 6 < r → τ r = σ r) →
      ∀ r, 6 < r → r - 6 ∈ p.regs → τ r = [] := by
    intro p hp τ hτ r hr6 hm
    rw [hτ r hr6]
    have := mem_regs_foldProg (pl := pl) (pi := pi) (ps := ps) (r := r - 6)
      (by rcases hp with rfl | rfl | rfl <;> simp [hm])
    rw [show r - 6 + 6 = r by omega] at this
    exact hσ r this (by omega)
  have e12 := hl.runs_copyShift x σ h0 h1 h6 (hsh pl (Or.inl rfl) σ fun _ _ => rfl)
  have e3 : Runs (move 6 3 1) (update σ 6 (toDat (l x)).ser) (update σ 3 (toDat (l x)).ser)
      (12 * dsize (l x) + 2) :=
    (runs_move (r := 6) (s := 3) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by funext z; simp only [update_apply]; split_ifs <;> first | omega | rfl |
        (subst_vars; simp [h0, h1, h2, h3, h4, h5, h6])) (by simp [dsize])
  have e45 := hi.runs_copyShift x (update σ 3 (toDat (l x)).ser) (by simp [h0]) (by simp [h1])
    (by simp [h6])
    (hsh pi (Or.inr (Or.inl rfl)) _ fun r hr => by simp [show r ≠ 3 by omega])
  have e6 : Runs (move 6 4 1) (update (update σ 3 (toDat (l x)).ser) 6 (toDat (init x)).ser)
      (update (update σ 3 (toDat (l x)).ser) 4 (toDat (init x)).ser)
      (12 * dsize (init x) + 2) :=
    (runs_move (r := 6) (s := 4) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by funext z; simp only [update_apply]; split_ifs <;> first | omega | rfl |
        (subst_vars; simp [h0, h1, h2, h3, h4, h5, h6])) (by simp [dsize])
  have e7 : Runs (move 0 2 1) (update (update σ 3 (toDat (l x)).ser) 4 (toDat (init x)).ser)
      (update (update (update (update σ 0 []) 2 (toDat x).ser) 3 (toDat (l x)).ser) 4
        (toDat (init x)).ser) (12 * dsize x + 2) :=
    (runs_move (r := 0) (s := 2) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (fold_store_e7 σ _ _ _ h0 h2) (by simp [h0, dsize])
  have eL := runs_foldLoop hs x (update (update σ 0 []) 2 (toDat x).ser) (by simp [h1]) (by simp)
    (by simp [h5]) (by simp [h6]) (fun r hr hr0 => by
      have := hsh ps (Or.inr (Or.inr rfl)) (update (update σ 0 []) 2 (toDat x).ser)
        (fun k hk => by simp [show k ≠ 0 by omega, show k ≠ 2 by omega]) (r + 6) (by omega)
        (by simpa using hr)
      exact this) (K x) (l x) (init x) (hK x)
  dsimp only
  have hRlen := length_ser_toDat ((l x).foldl (fun s g => step (x, (s, g))) (init x))
  generalize (toDat ((l x).foldl (fun s g => step (x, (s, g))) (init x))).ser = R at eL hRlen ⊢
  have e9 := runs_move (r := 4) (s := 0) (t := 1) (by decide)
    (update (update (update (update σ 0 []) 2 (toDat x).ser) 3 []) 4 R) (by simp [h1])
  rw [fold_store_e9 σ _ R h4] at e9
  have e10 := runs_clear 2 (update (update (update σ 0 R) 2 (toDat x).ser) 3 [])
  rw [fold_store_e10 σ _ R h2 h3] at e10
  clear hsh hσ
  refine ((e12.seq e3).seq ((e45.seq e6).seq (e7.seq (eL.seq (e9.seq e10))))).of_eq rfl ?_
  simp [hRlen]
  have : (toDat x).size = dsize x := rfl
  omega

/-- One more step of a fold over a prefix. -/
theorem foldl_take_succ {ε : Type*} (f : δ → ε → δ) (s : δ) (l : List ε) (i : ℕ)
    (hi : i < l.length) : (l.take (i + 1)).foldl f s = f ((l.take i).foldl f s) l[i] := by
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem hi]
  rfl

/-- **Fold over a list** (the loop primitive). The list, the initial state and the step are
polynomial-time, and all intermediate states are polynomially bounded in the input. -/
theorem PolyTime.foldl {l : α → List γ} {init : α → δ} {step : α × (δ × γ) → δ}
    (hl : PolyTime l) (hi : PolyTime init) (hs : PolyTime step)
    (hb : ∃ c, ∀ a, ∀ i ≤ (l a).length,
      dsize (((l a).take i).foldl (fun s g => step (a, (s, g))) (init a)) ≤
        c * (dsize a + 1) ^ c) :
    PolyTime fun a => (l a).foldl (fun s g => step (a, (s, g))) (init a) := by
  obtain ⟨pl, Tl, hpl, hTl⟩ := PolyTime.iff_computes.1 hl
  obtain ⟨pi, Ti, hpi, hTi⟩ := PolyTime.iff_computes.1 hi
  obtain ⟨ps, cs, hps⟩ := hs
  obtain ⟨c, hc⟩ := hb
  have hBd : PolyBound fun a : α => c * (dsize a + 1) ^ c :=
    PolyBound.of_polyBdd ⟨c, fun _ => le_rfl⟩ fun _ => le_rfl
  have hLd : PolyBound fun a => dsize (l a) := hl.sizeBound
  have hg : PolyBound fun a => dsize a + 2 * (c * (dsize a + 1) ^ c) + dsize (l a) + 2 :=
    ((PolyBound.dsize.add ((PolyBound.const 2).mul hBd)).add hLd).add (PolyBound.const 2)
  have hK : PolyBound fun a =>
      cs * (dsize a + 2 * (c * (dsize a + 1) ^ c) + dsize (l a) + 2 + 1) ^ cs +
      (40 * (dsize a + 2 * (c * (dsize a + 1) ^ c) + dsize (l a) + 2) + 30) :=
    (PolyBound.polyBdd_comp ⟨cs, fun _ => le_rfl⟩ hg).add
      (((PolyBound.const 40).mul hg).add (PolyBound.const 30))
  refine PolyTime.of_computes (hpl.foldl (fun a => cs * (dsize a +
      2 * (c * (dsize a + 1) ^ c) + dsize (l a) + 2 + 1) ^ cs +
      (40 * (dsize a + 2 * (c * (dsize a + 1) ^ c) + dsize (l a) + 2) + 30))
    hpi hps ?_) ?_
  · intro a i hi
    have h1 := hc a i hi.le
    have h2 := hc a (i + 1) hi
    rw [foldl_take_succ _ _ _ _ hi] at h2
    have h3 := dsize_lt_of_mem (List.getElem_mem hi)
    simp only [foldIterCost, dsize_pair]
    have hp : cs * (dsize a + (dsize (((l a).take i).foldl (fun s g => step (a, (s, g))) (init a))
        + dsize (l a)[i] + 1) + 1 + 1) ^ cs ≤
        cs * (dsize a + 2 * (c * (dsize a + 1) ^ c) + dsize (l a) + 2 + 1) ^ cs :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    omega
  · refine (((hTl.add hTi).add (hLd.mul (hK.add (PolyBound.const 2)))).add
      ((PolyBound.const 50).mul (((PolyBound.dsize.add hLd).add hi.sizeBound).add hBd))).add
      (PolyBound.const 40) |>.mono fun a => ?_
    have h1 := length_lt_dsize (l a)
    have h2 := hc a (l a).length le_rfl
    rw [List.take_length] at h2
    dsimp only
    have h3 := Nat.mul_le_mul_right ((cs * (dsize a + 2 * (c * (dsize a + 1) ^ c) +
      dsize (l a) + 2 +
      1) ^ cs + (40 * (dsize a + 2 * (c * (dsize a + 1) ^ c) + dsize (l a) + 2) + 30)) + 2) h1.le
    omega

end fold

end Machine

end MIPStar
