import LeanMipstar.Machine.Poly.Tree

/-!
# Closure properties of polynomial-time functions

The basic closure lemmas, modelled on `Mathlib.Computability.Primrec`:

* `PolyTime.id`, `PolyTime.const`, `PolyTime.comp`, `PolyTime.pair`, `PolyTime.fst`,
  `PolyTime.snd`, and the two-argument helpers `PolyTime₂.comp`, `PolyTime₂.comp₂`, ...
* `PolyTime.casesOn`: case analysis on whether the encoding of `f x` is `nil` or a `cons` of two
  encodings; specialised to trees (`PolyTime.datCasesOn`) and to Booleans (`PolyTime.cond`,
  `PolyTime.ite`).
* `PolyTime.eq` (decidable equality of encodable values) and the Boolean connectives.

Programs. A composite program runs the witnesses of its parts either unshifted (when no other
data is live) or shifted up by `6` (`p.rename (· + 6)`), so that registers `1`–`5` are free for
the glue code; register `6` is the input/output register of the shifted part.
-/

namespace MIPStar

namespace Machine

open Function Prog

namespace Prog

/-- A register of `p` is renamed to a register of `p.rename f`. -/
theorem mem_regs_rename (f : ℕ → ℕ) : ∀ {p : Prog} {r : ℕ}, r ∈ p.regs → f r ∈ (p.rename f).regs
  | skip, _, h => by simp [regs] at h
  | push _ _, _, h => by simp only [regs, Finset.mem_singleton] at h; simp [regs, rename, h]
  | pop _, _, h => by simp only [regs, Finset.mem_singleton] at h; simp [regs, rename, h]
  | seq p q, _, h => by
    simp only [regs, Finset.mem_union, rename] at h ⊢
    exact h.imp (mem_regs_rename f) (mem_regs_rename f)
  | case r a b c, _, h => by
    simp only [regs, Finset.mem_insert, Finset.mem_union, rename] at h ⊢
    rcases h with h | (h | h) | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (Or.inl (mem_regs_rename f h)))
    · exact Or.inr (Or.inl (Or.inr (mem_regs_rename f h)))
    · exact Or.inr (Or.inr (mem_regs_rename f h))
  | loop r b, _, h => by
    simp only [regs, Finset.mem_insert, rename] at h ⊢
    rcases h with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (mem_regs_rename f h)

/-- Glue code: `0 := true :: (0 ++ 6)` (the pair of register `0` and register `6`),
`6 := []`; scratch `1`. -/
def attachProg : Prog := move 0 6 1 ;; push 6 true ;; move 6 0 1

theorem runs_attachProg (τ : Store) (h1 : τ 1 = []) :
    Runs attachProg τ (update (update τ 6 []) 0 (true :: (τ 0 ++ τ 6)))
      (24 * ((τ 0).length + (τ 6).length) + 17) := by
  refine ((runs_move (r := 0) (s := 6) (t := 1) (by decide) τ h1).seq ((runs_push 6 true _).seq
    (runs_move (r := 6) (s := 0) (t := 1) (by decide) _ ?_))).of_eq ?_ ?_
  · simp [h1]
  · prog_ext
  · simp; omega

end Prog

section closure

variable {α β γ δ ε₁ ε₂ : Type*} [DEnc α] [DEnc β] [DEnc γ] [DEnc δ] [DEnc ε₁] [DEnc ε₂]

/-! ### Scratch registers of subprograms -/

/-- Scratch condition for a subprogram run shifted up by `k > 0`. -/
theorem scratch_shift {p Q : Prog} {k : ℕ} (hk : 0 < k) (hsub : (p.rename (· + k)).regs ⊆ Q.regs)
    {σ τ : Store} (hσ : ∀ r ∈ Q.regs, r ≠ 0 → σ r = []) (h : ∀ r, k < r → τ r = σ r) :
    ∀ r ∈ p.regs, r ≠ 0 → τ (r + k) = [] := fun r hr hr0 => by
  rw [h _ (by omega)]
  exact hσ _ (hsub (mem_regs_rename (· + k) hr)) (by omega)

/-- Scratch condition for an unshifted subprogram. -/
theorem scratch_sub {p Q : Prog} (hsub : p.regs ⊆ Q.regs) {σ τ : Store}
    (hσ : ∀ r ∈ Q.regs, r ≠ 0 → σ r = []) (h : ∀ r, r ≠ 0 → τ r = σ r) :
    ∀ r ∈ p.regs, r ≠ 0 → τ r = [] := fun r hr hr0 => by
  rw [h r hr0]; exact hσ r (hsub hr) hr0

/-- Agreement of an update chain with the original store away from the updated registers. -/
macro "agree_tac" : tactic =>
  `(tactic| (intro r hr; simp only [Function.update_apply]; split_ifs <;>
    first | omega | rfl | simp_all))

/-- Membership of a register in the register set of a concrete program. -/
macro "regs_tac" : tactic =>
  `(tactic| (intro r hr; simp [regs, hr]))

/-! ### Identity, constants, composition -/

/-- The empty program computes the identity. -/
theorem ProgComputes.id : ProgComputes skip (fun x : α => x) fun _ => 0 :=
  fun x σ h0 _ => (runs_skip σ).of_eq (by rw [← h0, update_eq_self]) le_rfl

/-- **Identity.** -/
theorem PolyTime.id : PolyTime fun x : α => x :=
  PolyTime.of_computes ProgComputes.id (PolyBound.const 0)

/-- Program for a constant: clear the input, write the constant. -/
def constProg (w : List Bool) : Prog := clear 0 ;; pushConst 0 w

theorem ProgComputes.const (b : β) :
    ProgComputes (constProg (toDat b).ser) (fun _ : α => b) fun x => 3 * dsize x + 1 + dsize b :=
  fun x σ h0 _ => ((runs_clear 0 σ).seq (runs_pushConst 0 _ _)).of_eq (by simp)
    (by simp [h0, dsize])

/-- **Constants.** -/
theorem PolyTime.const (b : β) : PolyTime fun _ : α => b :=
  PolyTime.of_computes (ProgComputes.const b)
    (((PolyBound.const 3).mul PolyBound.dsize).add (PolyBound.const _) |>.add (PolyBound.const _))

theorem ProgComputes.comp {pf pg : Prog} {f : α → β} {g : β → γ} {Tf : α → ℕ} {Tg : β → ℕ}
    (hg : ProgComputes pg g Tg) (hf : ProgComputes pf f Tf) :
    ProgComputes (pf ;; pg) (fun x => g (f x)) fun x => Tf x + Tg (f x) := by
  intro x σ h0 hs
  have e1 := hf x σ h0 (scratch_sub (by regs_tac) hs fun _ _ => rfl)
  have e2 := hg (f x) (update σ 0 (toDat (f x)).ser) (by simp)
    (scratch_sub (by regs_tac) hs fun r hr => by simp [hr])
  exact (e1.seq e2).of_eq (by simp) le_rfl

/-- **Composition.** -/
theorem PolyTime.comp {g : β → γ} {f : α → β} (hg : PolyTime g) (hf : PolyTime f) :
    PolyTime fun x => g (f x) := by
  obtain ⟨pg, Tg, hpg, hTg⟩ := PolyTime.iff_computes.1 hg
  obtain ⟨pf, Tf, hpf, hTf⟩ := PolyTime.iff_computes.1 hf
  exact PolyTime.of_computes (hpg.comp hpf) (hTf.add (hTg.comp hf.sizeBound))

/-! ### Pairs -/

/-- Program for `x ↦ (f x, g x)`: both witnesses run shifted to register `6`; their outputs are
parked in registers `2` and `3`. -/
def pairProg (pf pg : Prog) : Prog :=
  copy 0 6 1 ;; pf.rename (· + 6) ;; move 6 2 1 ;; move 0 6 1 ;; pg.rename (· + 6) ;;
    move 6 3 1 ;; move 3 0 1 ;; move 2 0 1 ;; push 0 true

theorem ProgComputes.pair {pf pg : Prog} {f : α → β} {g : α → γ} {Tf Tg : α → ℕ}
    (hf : ProgComputes pf f Tf) (hg : ProgComputes pg g Tg) :
    ProgComputes (pairProg pf pg) (fun x => (f x, g x))
      fun x => Tf x + Tg x + 40 * (dsize x + dsize (f x) + dsize (g x)) + 20 := by
  intro x σ h0 hs
  have h1 : σ 1 = [] := hs 1 (by simp [pairProg, copy, moveRev, forBits, regs]) one_ne_zero
  have h2 : σ 2 = [] := hs 2 (by simp [pairProg, move, moveRev, forBits, regs]) (by decide)
  have h3 : σ 3 = [] := hs 3 (by simp [pairProg, move, moveRev, forBits, regs]) (by decide)
  have h6 : σ 6 = [] := hs 6 (by simp [pairProg, copy, unload, moveRev, forBits, regs])
    (by decide)
  set X := (toDat x).ser with hX
  set F := (toDat (f x)).ser with hF
  set G := (toDat (g x)).ser with hG
  have e1 : Runs (copy 0 6 1) σ (update σ 6 X) (13 * X.length + 2) :=
    (runs_copy (r := 0) (s := 6) (t := 1) (by decide) σ h1).of_eq (by rw [h0, h6, List.append_nil])
      (by rw [h0])
  have e2 : Runs (pf.rename (· + 6)) (update σ 6 X) (update σ 6 F) (Tf x) :=
    (hf.shift 6 x _ (by rw [update_self]) (scratch_shift (by decide)
      (fun r hr => by simp [pairProg, regs, hr]) hs (by agree_tac))).of_eq
      (by rw [update_idem]) le_rfl
  have e3 : Runs (move 6 2 1) (update σ 6 F) (update σ 2 F) (12 * F.length + 2) :=
    (runs_move (r := 6) (s := 2) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by funext z; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  have e4 : Runs (move 0 6 1) (update σ 2 F) (update (update (update σ 2 F) 0 []) 6 X)
      (12 * X.length + 2) :=
    (runs_move (r := 0) (s := 6) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by simp [h0, h6]) (by simp [h0])
  have e5 : Runs (pg.rename (· + 6)) (update (update (update σ 2 F) 0 []) 6 X)
      (update (update (update σ 2 F) 0 []) 6 G) (Tg x) :=
    (hg.shift 6 x _ (by rw [update_self]) (scratch_shift (by decide)
      (fun r hr => by simp [pairProg, regs, hr]) hs (by agree_tac))).of_eq
      (by rw [update_idem]) le_rfl
  clear hs hf hg
  have e6 : Runs (move 6 3 1) (update (update (update σ 2 F) 0 []) 6 G)
      (update (update (update σ 2 F) 0 []) 3 G) (12 * G.length + 2) :=
    (runs_move (r := 6) (s := 3) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by funext z; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  have e7 : Runs (move 3 0 1) (update (update (update σ 2 F) 0 []) 3 G)
      (update (update σ 2 F) 0 G) (12 * G.length + 2) :=
    (runs_move (r := 3) (s := 0) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by funext z; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  have e8 : Runs (move 2 0 1) (update (update σ 2 F) 0 G) (update σ 0 (F ++ G))
      (12 * F.length + 2) :=
    (runs_move (r := 2) (s := 0) (t := 1) (by decide) _ (by simp [h1])).of_eq
      (by funext z; simp only [update_apply]; split_ifs <;> simp_all) (by simp)
  have e9 := runs_push 0 true (update σ 0 (F ++ G))
  refine (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9)))))))).of_eq
    (by rw [update_idem]; rfl) ?_
  simp only [hX, hF, hG, length_ser_toDat]; omega

/-- **Pairing.** -/
theorem PolyTime.pair {f : α → β} {g : α → γ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun x => (f x, g x) := by
  obtain ⟨pf, Tf, hpf, hTf⟩ := PolyTime.iff_computes.1 hf
  obtain ⟨pg, Tg, hpg, hTg⟩ := PolyTime.iff_computes.1 hg
  exact PolyTime.of_computes (hpf.pair hpg) (((hTf.add hTg).add ((PolyBound.const 40).mul
    ((PolyBound.dsize.add hf.sizeBound).add hg.sizeBound))).add (PolyBound.const 20))

theorem ProgComputes.fst :
    ProgComputes fstProg (Prod.fst : α × β → α) fun x => 28 * dsize x + 10 := by
  rintro ⟨a, b⟩ σ h0 hs
  have := runs_fstProg (toDat a) (toDat b) σ (by simpa using h0)
    (hs 1 (by decide) (by decide)) (hs 2 (by decide) (by decide)) (hs 3 (by decide) (by decide))
  exact this.mono (by simp [dsize])

theorem ProgComputes.snd :
    ProgComputes sndProg (Prod.snd : α × β → β) fun x => 16 * dsize x + 5 := by
  rintro ⟨a, b⟩ σ h0 hs
  have := runs_sndProg (toDat a) (toDat b) σ (by simpa using h0)
    (hs 1 (by decide) (by decide)) (hs 2 (by decide) (by decide)) (hs 3 (by decide) (by decide))
  exact this.mono (by simp [dsize]; omega)

/-- **First projection.** -/
theorem PolyTime.fst : PolyTime (Prod.fst : α × β → α) :=
  PolyTime.of_computes ProgComputes.fst (((PolyBound.const 28).mul PolyBound.dsize).add
    (PolyBound.const 10))

/-- **Second projection.** -/
theorem PolyTime.snd : PolyTime (Prod.snd : α × β → β) :=
  PolyTime.of_computes ProgComputes.snd (((PolyBound.const 16).mul PolyBound.dsize).add
    (PolyBound.const 5))

/-! ### Two-argument helpers -/

section two

variable {ε : Type*} [DEnc ε]

/-- Plug two functions into a two-argument function. -/
theorem PolyTime₂.comp {h : β → γ → δ} {f : α → β} {g : α → γ} (hh : PolyTime₂ h)
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun x => h (f x) (g x) :=
  PolyTime.comp hh (hf.pair hg)

/-- Plug two two-argument functions into a two-argument function. -/
theorem PolyTime₂.comp₂ {h : γ → δ → ε} {f : α → β → γ} {g : α → β → δ} (hh : PolyTime₂ h)
    (hf : PolyTime₂ f) (hg : PolyTime₂ g) : PolyTime₂ fun a b => h (f a b) (g a b) :=
  hh.comp hf hg

/-- Post-compose a two-argument function. -/
theorem PolyTime.comp₂ {h : γ → δ} {f : α → β → γ} (hh : PolyTime h) (hf : PolyTime₂ f) :
    PolyTime₂ fun a b => h (f a b) :=
  hh.comp hf

/-- The left argument. -/
theorem PolyTime₂.left : PolyTime₂ fun (a : α) (_ : β) => a := PolyTime.fst

/-- The right argument. -/
theorem PolyTime₂.right : PolyTime₂ fun (_ : α) (b : β) => b := PolyTime.snd

/-- A function on pairs, curried. -/
theorem PolyTime.to₂ {f : α × β → γ} (hf : PolyTime f) : PolyTime₂ fun a b => f (a, b) :=
  hf.comp (PolyTime.fst.pair PolyTime.snd)

/-- A curried function, uncurried. -/
theorem PolyTime₂.uncurry {f : α → β → γ} (hf : PolyTime₂ f) :
    PolyTime fun p : α × β => f p.1 p.2 := hf

end two

/-- Tree constructor. -/
theorem PolyTime.datCons {f g : α → Dat} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun x => Dat.cons (f x) (g x) :=
  (hf.pair hg).congr fun _ => rfl

/-! ### Case analysis -/

/-- Program for case analysis on the encoding of `f x`: `pg` on `x` if it is `nil`, `ph` on
`(x, f x)` if it is a `cons`. -/
def casesProg (pf pg ph : Prog) : Prog :=
  copy 0 6 1 ;; pf.rename (· + 6) ;; case 6 skip (pop 6 ;; pg) (attachProg ;; ph)

theorem ProgComputes.casesOn {pf pg ph : Prog} {f : α → δ} {g : α → γ}
    {h : α × (ε₁ × ε₂) → γ} {k : α → γ} {Tf Tg T' : α → ℕ} {Th : α × (ε₁ × ε₂) → ℕ}
    (hf : ProgComputes pf f Tf) (hg : ProgComputes pg g Tg) (hh : ProgComputes ph h Th)
    (hT : ∀ x a b, toDat (f x) = .cons (toDat a) (toDat b) → Th (x, (a, b)) ≤ T' x)
    (hk : ∀ x, (toDat (f x) = .nil ∧ k x = g x) ∨
      ∃ a b, toDat (f x) = .cons (toDat a) (toDat b) ∧ k x = h (x, (a, b))) :
    ProgComputes (casesProg pf pg ph) k
      fun x => Tf x + Tg x + T' x + 40 * (dsize x + dsize (f x)) + 30 := by
  intro x σ h0 hs
  have h1 : σ 1 = [] := hs 1 (by simp [casesProg, copy, moveRev, forBits, regs]) one_ne_zero
  have h6 : σ 6 = [] := hs 6 (by simp [casesProg, copy, unload, moveRev, forBits, regs])
    (by decide)
  have e1 : Runs (copy 0 6 1) σ (update σ 6 (toDat x).ser) (13 * dsize x + 2) :=
    (runs_copy (r := 0) (s := 6) (t := 1) (by decide) σ h1).of_eq (by rw [h0, h6, List.append_nil])
      (by rw [h0, length_ser_toDat])
  have e2 : Runs (pf.rename (· + 6)) (update σ 6 (toDat x).ser) (update σ 6 (toDat (f x)).ser)
      (Tf x) :=
    (hf.shift 6 x _ (by rw [update_self]) (scratch_shift (by decide)
      (fun r hr => by simp [casesProg, regs, hr]) hs (by agree_tac))).of_eq
      (by rw [update_idem]) le_rfl
  rcases hk x with ⟨hnil, hkx⟩ | ⟨a, b, hcons, hkx⟩
  · have ep : Runs (pop 6) (update σ 6 (toDat (f x)).ser) σ 1 :=
      (runs_pop 6 _).of_eq (by rw [update_idem, update_self, hnil]; simp [← h6]) le_rfl
    have eg := hg x σ h0 (scratch_sub (fun r hr => by simp [casesProg, regs, hr]) hs
      fun _ _ => rfl)
    refine (e1.seq (e2.seq (Runs.caseF (l := []) (by simp [hnil]) (ep.seq eg)))).of_eq
      (by rw [hkx]) ?_
    dsimp only; omega
  · have ea : Runs attachProg (update σ 6 (toDat (f x)).ser)
        (update σ 0 (toDat (x, (a, b))).ser)
        (24 * (dsize x + dsize (f x)) + 17) := by
      refine (runs_attachProg _ (by simp [h1])).of_eq ?_ (by simp [h0, dsize])
      funext z; simp only [update_apply]
      split_ifs <;> simp_all
    have eh := hh (x, (a, b)) (update σ 0 (toDat (x, (a, b))).ser) (by rw [update_self])
      (scratch_sub
      (fun r hr => by simp [casesProg, regs, hr]) hs fun r hr => by simp [hr])
    have := hT x a b hcons
    refine (e1.seq (e2.seq (Runs.caseT (l := (toDat a).ser ++ (toDat b).ser)
      (by simp [hcons]) (ea.seq eh)))).of_eq (by rw [hkx, update_idem]) ?_
    dsimp only; omega

/-- **Case analysis on an encoding.** If the encoding of `f x` is either `nil` (then the value
is `g x`) or the `cons` of the encodings of some `a : ε₁` and `b : ε₂` (then the value is
`h (x, (a, b))`), the function is polynomial-time. This covers trees, lists, options, Booleans. -/
theorem PolyTime.casesOn {f : α → δ} {g : α → γ} {h : α × (ε₁ × ε₂) → γ} {k : α → γ}
    (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h)
    (hk : ∀ x, (toDat (f x) = .nil ∧ k x = g x) ∨
      ∃ a b, toDat (f x) = .cons (toDat a) (toDat b) ∧ k x = h (x, (a, b))) :
    PolyTime k := by
  obtain ⟨pf, Tf, hpf, hTf⟩ := PolyTime.iff_computes.1 hf
  obtain ⟨pg, Tg, hpg, hTg⟩ := PolyTime.iff_computes.1 hg
  obtain ⟨ph, c, hph⟩ := hh
  refine PolyTime.of_computes (hpf.casesOn hpg (Th := fun y => c * (dsize y + 1) ^ c)
    (T' := fun x => c * (dsize x + dsize (f x) + 1 + 1) ^ c) hph ?_ hk) ?_
  · intro x a b hc
    have e : dsize (f x) = dsize a + dsize b + 1 := by simp [dsize, hc]
    simp only [dsize_pair, e]
    exact le_of_eq (by ring_nf)
  · exact ((((hTf.add hTg).add (PolyBound.polyBdd_comp ⟨c, fun s => le_rfl⟩
      ((PolyBound.dsize.add hf.sizeBound).add (PolyBound.const 1)))).add
      ((PolyBound.const 40).mul (PolyBound.dsize.add hf.sizeBound))).add (PolyBound.const 30))

/-- **Case analysis on a tree.** -/
theorem PolyTime.datCasesOn {f : α → Dat} {g : α → γ} {h : α × (Dat × Dat) → γ}
    (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun x => match f x with
      | .nil => g x
      | .cons a b => h (x, (a, b)) := by
  refine PolyTime.casesOn hf hg hh fun x => ?_
  cases hfx : f x with
  | nil => exact Or.inl ⟨hfx ▸ rfl, rfl⟩
  | cons a b => exact Or.inr ⟨a, b, by simp [hfx], rfl⟩

/-- **Conditional** on a polynomial-time Boolean. -/
theorem PolyTime.cond {b : α → Bool} {g h : α → γ} (hb : PolyTime b) (hg : PolyTime g)
    (hh : PolyTime h) : PolyTime fun x => cond (b x) (g x) (h x) := by
  refine PolyTime.casesOn (h := fun y : α × (Unit × Unit) => g y.1) hb hh
    (hg.comp PolyTime.fst) fun x => ?_
  cases hbx : b x with
  | false => exact Or.inl ⟨by simp [hbx], rfl⟩
  | true => exact Or.inr ⟨(), (), by simp [hbx], rfl⟩

/-- **If-then-else** on a polynomial-time decidable predicate. -/
theorem PolyTime.ite {p : α → Prop} [DecidablePred p] {g h : α → γ}
    (hp : PolyTime fun x => decide (p x)) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun x => if p x then g x else h x :=
  (PolyTime.cond hp hg hh).congr fun x => by by_cases hx : p x <;> simp [hx]

/-! ### Equality and Boolean connectives -/

theorem ProgComputes.eqPair [DecidableEq α] :
    ProgComputes eqProg (fun p : α × α => decide (p.1 = p.2)) fun y => 70 * dsize y + 50 := by
  rintro ⟨a, b⟩ σ h0 hs
  have := runs_eqProg (toDat a) (toDat b) σ (by simpa using h0)
    (hs 1 (by decide) (by decide)) (hs 2 (by decide) (by decide)) (hs 3 (by decide) (by decide))
    (hs 4 (by decide) (by decide)) (hs 5 (by decide) (by decide))
  exact this.of_eq (by simp only [toDat_inj]) (by simp [dsize])

/-- **Decidable equality** of the two components of a pair. -/
theorem PolyTime.eqPair [DecidableEq α] : PolyTime fun p : α × α => decide (p.1 = p.2) :=
  PolyTime.of_computes ProgComputes.eqPair (((PolyBound.const 70).mul PolyBound.dsize).add
    (PolyBound.const 50))

/-- **Decidable equality** of two polynomial-time functions. -/
theorem PolyTime.eq [DecidableEq β] {f g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun x => decide (f x = g x) :=
  PolyTime.eqPair.comp (hf.pair hg)

/-- Boolean negation. -/
theorem PolyTime.not {b : α → Bool} (hb : PolyTime b) : PolyTime fun x => !b x :=
  (PolyTime.cond hb (PolyTime.const false) (PolyTime.const true)).congr fun x => by
    cases b x <;> rfl

/-- Boolean conjunction. -/
theorem PolyTime.and {b c : α → Bool} (hb : PolyTime b) (hc : PolyTime c) :
    PolyTime fun x => b x && c x :=
  (PolyTime.cond hb hc (PolyTime.const false)).congr fun x => by cases b x <;> rfl

/-- Boolean disjunction. -/
theorem PolyTime.or {b c : α → Bool} (hb : PolyTime b) (hc : PolyTime c) :
    PolyTime fun x => b x || c x :=
  (PolyTime.cond hb (PolyTime.const true) hc).congr fun x => by cases b x <;> rfl

end closure

end Machine

end MIPStar
