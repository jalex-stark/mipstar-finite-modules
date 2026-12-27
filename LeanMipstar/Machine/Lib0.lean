import LeanMipstar.Machine.Hoare

/-!
# Starter library of structured programs

## Conventions (read this before writing library code)

* **Registers are parameters.** A routine is a Lean function from register numbers to `Prog`,
  e.g. `copy r s t`. (Routines written on fixed registers `0, 1, 2, …` can be moved anywhere
  with `Prog.rename` and `Runs.rename`; parameterising directly is usually lighter.)
* **Scratch registers are parameters too, listed last.** Each routine takes the scratch
  registers it uses as extra arguments. The caller guarantees that all register arguments are
  pairwise distinct (hypothesis `hd : [r, s, t].Nodup`, or `r ≠ s` for two registers) and that
  the scratch registers are *empty on entry*; the routine guarantees that they are *empty on
  exit*. Hence the scratch registers do not appear in the final store at all: the spec reads
  `Runs (copy r s t) σ (update σ s (σ r ++ σ s)) …` under `σ t = []`. A caller can reuse the
  same scratch registers for every routine it calls in sequence.
* **Specs are functional.** Each routine `foo` has `runs_foo : Runs (foo …) σ (final σ) (cost σ)`
  with `final σ` an explicit chain of `Function.update`s of `σ` on the output registers only
  (so "all other registers are unchanged" is part of the statement) and `cost σ` an explicit
  linear expression in the lengths involved.
* **Store equations** are closed with `prog_ext` (`funext` + `Function.update_apply` +
  `split_ifs` + `simp_all`), cost inequalities with `simp`/`omega`.

## Worked example

`dup r s t := copy r s t ;; copy r s t` puts two copies of `r` in front of `s`:
```
theorem runs_dup (hd : [r, s, t].Nodup) (σ : Store) (ht : σ t = []) :
    Runs (dup r s t) σ (update σ s (σ r ++ σ r ++ σ s)) (26 * (σ r).length + 4) := by
  -- after the first copy, `r` and `t` are unchanged and `s` is `σ r ++ σ s`
  refine ((runs_copy hd σ ht).seq (runs_copy hd _ ?_)).of_eq ?_ ?_
  · simpa [update_of_ne (hd t ≠ s)] using ht   -- scratch still empty
  · prog_ext                                  -- final store
  · simp; omega                               -- cost
```
(see `runs_dup` below for the actual proof).

## Contents
`clear`, `moveRev`, `move`, `unload`, `copy`, `lengthU`, `append`, `reverse`, `ifEmpty`,
`pushConst`, `eqTest`, `dup`.
-/

namespace MIPStar

namespace Machine

namespace Prog

open Function

/-- Extensionality for stores built with `Function.update`. -/
macro "prog_ext" : tactic =>
  `(tactic| (funext z; simp only [Function.update_apply, cond_true,
    cond_false]; split_ifs <;> (try subst_vars) <;> simp_all))

/-- Turn `hd : [r, s, …].Nodup` into the hypotheses `r ≠ s`, … -/
macro "nodup_ne " hd:ident : tactic =>
  `(tactic| simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true, ← ne_eq] at $hd:ident)

/-- `update_of_ne` with the inequality the other way round (so that `simp` can use either
orientation of a hypothesis `r ≠ s`). -/
@[simp] theorem update_of_ne' {a a' : ℕ} (h : a' ≠ a) (f : Store) (v : List Bool) :
    update f a' v a = f a := update_of_ne (Ne.symm h) v f

/-! ### clear -/

/-- Empty register `r`. -/
def clear (r : ℕ) : Prog := loop r (pop r)

theorem runs_clear (r : ℕ) (σ : Store) :
    Runs (clear r) σ (update σ r []) (3 * (σ r).length + 1) := by
  generalize h : σ r = xs
  induction xs generalizing σ with
  | nil => rw [← h, update_eq_self]; exact (Runs.loopDone h).mono (by omega)
  | cons x xs ih =>
    have h2 := ih (update σ r (σ r).tail) (by simp [h])
    refine (Runs.loopStep (by simp [h]) (runs_pop r σ) h2).of_eq (by simp) ?_
    simp only [List.length_cons]; omega

/-! ### moveRev, move -/

/-- Pop everything from `r` onto `s` (reversing): `s := reverse r ++ s`, `r := []`. -/
def moveRev (r s : ℕ) : Prog := forBits r (push s false) (push s true)

theorem forBitsFun_moveRev {r s : ℕ} (hrs : r ≠ s) : ∀ (xs : List Bool) (σ : Store),
    forBitsFun r (fun τ => update τ s (false :: τ s)) (fun τ => update τ s (true :: τ s)) xs σ =
      update (update σ r []) s (xs.reverse ++ σ s)
  | [], σ => by simp only [forBitsFun]; prog_ext
  | b :: bs, σ => by
    rw [forBitsFun, forBitsFun_moveRev hrs bs]; cases b <;> prog_ext

theorem runs_moveRev {r s : ℕ} (hrs : r ≠ s) (σ : Store) :
    Runs (moveRev r s) σ (update (update σ r []) s ((σ r).reverse ++ σ s))
      (6 * (σ r).length + 1) :=
  (runs_forBits (fun τ => runs_push s false τ) (fun τ => runs_push s true τ)
    (fun τ => update_of_ne hrs _ _) (fun τ => update_of_ne hrs _ _) σ).of_eq
    (forBitsFun_moveRev hrs _ σ) (by simp; omega)

/-- Move `r` in front of `s` (order kept): `s := r ++ s`, `r := []`; scratch `t`. -/
def move (r s t : ℕ) : Prog := moveRev r t ;; moveRev t s

theorem runs_move {r s t : ℕ} (hd : [r, s, t].Nodup) (σ : Store) (ht : σ t = []) :
    Runs (move r s t) σ (update (update σ r []) s (σ r ++ σ s)) (12 * (σ r).length + 2) := by
  nodup_ne hd
  obtain ⟨⟨hrs, hrt⟩, hst⟩ := hd
  refine ((runs_moveRev hrt σ).seq (runs_moveRev (Ne.symm hst).symm.symm _)).of_eq ?_ ?_
  · prog_ext
  · simp [ht]; omega

/-! ### unload, copy, lengthU -/

/-- Pop `t` bit by bit; for each bit `b` push `b` on `r` and `cond b c1 c0` on `s`. -/
def unload (t r s : ℕ) (c0 c1 : Bool) : Prog :=
  forBits t (push r false ;; push s c0) (push r true ;; push s c1)

theorem forBitsFun_unload {t r s : ℕ} {c0 c1 : Bool} (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s) :
    ∀ (xs : List Bool) (σ : Store),
    forBitsFun t
      (fun τ => update (update τ r (false :: τ r)) s (c0 :: update τ r (false :: τ r) s))
      (fun τ => update (update τ r (true :: τ r)) s (c1 :: update τ r (true :: τ r) s)) xs σ =
      update (update (update σ t []) r (xs.reverse ++ σ r)) s
        ((xs.map fun b => cond b c1 c0).reverse ++ σ s)
  | [], σ => by simp only [forBitsFun]; prog_ext
  | b :: bs, σ => by
    rw [forBitsFun, forBitsFun_unload hrs htr hts bs]; cases b <;> prog_ext

theorem runs_unload {t r s : ℕ} (c0 c1 : Bool) (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    (σ : Store) :
    Runs (unload t r s c0 c1) σ (update (update (update σ t []) r ((σ t).reverse ++ σ r)) s
        (((σ t).map fun b => cond b c1 c0).reverse ++ σ s)) (7 * (σ t).length + 1) :=
  (runs_forBits (fun τ => (runs_push r false τ).seq (runs_push s c0 _))
    (fun τ => (runs_push r true τ).seq (runs_push s c1 _))
    (fun τ => by simp [update_of_ne htr, update_of_ne hts])
    (fun τ => by simp [update_of_ne htr, update_of_ne hts]) σ).of_eq
    (forBitsFun_unload hrs htr hts _ σ) (by simp; omega)

/-- Copy `r` in front of `s`, keeping `r`: `s := r ++ s`; scratch `t`. -/
def copy (r s t : ℕ) : Prog := moveRev r t ;; unload t r s false true

theorem runs_copy {r s t : ℕ} (hd : [r, s, t].Nodup) (σ : Store) (ht : σ t = []) :
    Runs (copy r s t) σ (update σ s (σ r ++ σ s)) (13 * (σ r).length + 2) := by
  nodup_ne hd
  obtain ⟨⟨hrs, hrt⟩, hst⟩ := hd
  have hid : (fun b : Bool => cond b true false) = id := by funext b; cases b <;> rfl
  refine ((runs_moveRev hrt σ).seq (runs_unload false true hrs (Ne.symm hrt) (Ne.symm hst)
    _)).of_eq ?_ ?_
  · simp only [hid, List.map_id]; prog_ext
  · simp [ht, update_of_ne hrt.symm, update_of_ne hst.symm]; omega

/-- Unary length: `d := replicate (length r) true ++ d`, keeping `r`; scratch `t`. -/
def lengthU (r d t : ℕ) : Prog := moveRev r t ;; unload t r d true true

theorem runs_lengthU {r d t : ℕ} (hd : [r, d, t].Nodup) (σ : Store) (ht : σ t = []) :
    Runs (lengthU r d t) σ (update σ d (List.replicate (σ r).length true ++ σ d))
      (13 * (σ r).length + 2) := by
  nodup_ne hd
  obtain ⟨⟨hrs, hrt⟩, hst⟩ := hd
  refine ((runs_moveRev hrt σ).seq (runs_unload true true hrs (Ne.symm hrt) (Ne.symm hst)
    _)).of_eq ?_ ?_
  · simp only [Bool.cond_self, List.map_const', List.reverse_replicate]; prog_ext
  · simp [ht, update_of_ne hrt.symm, update_of_ne hst.symm]; omega

/-! ### append, reverse -/

/-- Append `r` at the end of `s`, keeping `r`: `s := s ++ r`; scratch `t`, `u`. -/
def append (r s t u : ℕ) : Prog := moveRev s t ;; copy r s u ;; moveRev t s

theorem runs_append {r s t u : ℕ} (hd : [r, s, t, u].Nodup) (σ : Store) (ht : σ t = [])
    (hu : σ u = []) :
    Runs (append r s t u) σ (update σ s (σ s ++ σ r))
      (13 * (σ r).length + 12 * (σ s).length + 4) := by
  have hd' := hd
  nodup_ne hd'
  obtain ⟨⟨hrs, hrt, hru⟩, ⟨hst, hsu⟩, htu⟩ := hd'
  have h1 := runs_moveRev hst σ
  have h2 := runs_copy (r := r) (s := s) (t := u) (by simp [*])
    (update (update σ s []) t ((σ s).reverse ++ σ t)) (by simp [*])
  refine (h1.seq (h2.seq (runs_moveRev (Ne.symm hst) _))).of_eq ?_ ?_
  · prog_ext
  · simp [*]; omega

/-- Reverse `r` in place; scratch `t`, `u`. -/
def reverse (r t u : ℕ) : Prog := moveRev r t ;; moveRev t u ;; moveRev u r

theorem runs_reverse {r t u : ℕ} (hd : [r, t, u].Nodup) (σ : Store) (ht : σ t = [])
    (hu : σ u = []) :
    Runs (reverse r t u) σ (update σ r (σ r).reverse) (18 * (σ r).length + 3) := by
  nodup_ne hd
  obtain ⟨⟨hrt, hru⟩, htu⟩ := hd
  refine ((runs_moveRev hrt σ).seq ((runs_moveRev htu _).seq
    (runs_moveRev (Ne.symm hru) _))).of_eq ?_ ?_
  · prog_ext
  · simp [*]; omega

/-! ### ifEmpty, pushConst -/

/-- `if r = [] then p else q` (register `r` is not popped). -/
def ifEmpty (r : ℕ) (p q : Prog) : Prog := case r p q q

theorem Runs.ifEmpty_nil {r : ℕ} {p q : Prog} {σ σ' : Store} {n : ℕ} (hr : σ r = [])
    (h : Runs p σ σ' n) : Runs (ifEmpty r p q) σ σ' (n + 2) := Runs.caseNil hr h

theorem Runs.ifEmpty_ne {r : ℕ} {p q : Prog} {σ σ' : Store} {n : ℕ} (hr : σ r ≠ [])
    (h : Runs q σ σ' n) : Runs (ifEmpty r p q) σ σ' (n + 2) := by
  obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil hr
  exact Runs.caseCons hx (by cases x <;> exact h)

/-- Push the constant string `w` in front of register `r`: `r := w ++ r`. -/
def pushConst (r : ℕ) : List Bool → Prog
  | [] => skip
  | b :: w => pushConst r w ;; push r b

theorem runs_pushConst (r : ℕ) : ∀ (w : List Bool) (σ : Store),
    Runs (pushConst r w) σ (update σ r (w ++ σ r)) w.length
  | [], σ => (runs_skip σ).of_eq (by simp) le_rfl
  | b :: w, σ => ((runs_pushConst r w σ).seq (runs_push r b _)).of_eq (by simp) (by simp)

theorem codeLen_pushConst (r : ℕ) : ∀ w : List Bool, (pushConst r w).codeLen = w.length
  | [] => rfl
  | b :: w => by simp [pushConst, codeLen, codeLen_pushConst r w]

/-! ### Equality test -/

/-- Mismatch handler of `eqTest`: clear both working registers, record the mismatch. -/
def eqMismatch (a b c : ℕ) : Prog := clear a ;; clear b ;; push c true

/-- Loop body of `eqTest`: compare and drop the heads of `a` and `b`. -/
def eqBody (a b c : ℕ) : Prog :=
  case a skip (case b (eqMismatch a b c) (pop a ;; pop b) (eqMismatch a b c))
    (case b (eqMismatch a b c) (eqMismatch a b c) (pop a ;; pop b))

/-- Equality test: `f := decide (r = s) :: f`, keeping `r`, `s`; scratch `a`, `b`, `c`. -/
def eqTest (r s f a b c : ℕ) : Prog :=
  copy r a c ;; copy s b c ;; loop a (eqBody a b c) ;;
    case b skip (clear b ;; push c true) (clear b ;; push c true) ;;
    case c (push f true) (push f false) (pop c ;; push f false)

/-- Contents of `b` and `c` after the comparison loop of `eqTest`. -/
def eqTestRes : List Bool → List Bool → List Bool × List Bool
  | [], ys => (ys, [])
  | _ :: _, [] => ([], [true])
  | x :: xs, y :: ys => if x = y then eqTestRes xs ys else ([], [true])

theorem eqTestRes_fst_length : ∀ xs ys : List Bool, (eqTestRes xs ys).1.length ≤ ys.length
  | [], ys => le_rfl
  | _ :: _, [] => le_rfl
  | x :: xs, y :: ys => by
    simp only [eqTestRes]; split_ifs
    · exact (eqTestRes_fst_length xs ys).trans (by simp)
    · simp

theorem eqTestRes_snd : ∀ xs ys : List Bool, (eqTestRes xs ys).1 ≠ [] →
    (eqTestRes xs ys).2 = []
  | [], ys, _ => rfl
  | _ :: _, [], h => absurd rfl h
  | x :: xs, y :: ys, h => by
    simp only [eqTestRes] at h ⊢; split_ifs at h ⊢
    · exact eqTestRes_snd xs ys h
    · exact absurd rfl h

theorem eqTestRes_post : ∀ xs ys : List Bool,
    (eqTestRes xs ys).1 = [] → ((eqTestRes xs ys).2 = [] ↔ xs = ys)
  | [], ys, h => by rcases ys with _ | _ <;> simp_all [eqTestRes]
  | _ :: _, [], _ => by simp [eqTestRes]
  | x :: xs, y :: ys, h => by
    simp only [eqTestRes] at h ⊢; split_ifs at h ⊢ with hxy
    · rw [eqTestRes_post xs ys h]; simp [hxy]
    · simp [hxy]

theorem eqTestRes_snd_cases : ∀ xs ys : List Bool,
    (eqTestRes xs ys).2 = [] ∨ (eqTestRes xs ys).2 = [true]
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | x :: xs, y :: ys => by
    simp only [eqTestRes]; split_ifs
    · exact eqTestRes_snd_cases xs ys
    · exact Or.inr rfl

theorem runs_eqMismatch {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (τ : Store) :
    Runs (eqMismatch a b c) τ (update (update (update τ a []) b []) c (true :: τ c))
      (3 * ((τ a).length + (τ b).length) + 3) := by
  refine ((runs_clear a τ).seq ((runs_clear b _).seq (runs_push c true _))).of_eq ?_ ?_
  · prog_ext
  · simp [update_of_ne hab.symm]; omega

theorem runs_eqLoop {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (xs ys : List Bool) (σ : Store), σ a = xs → σ b = ys → σ c = [] →
    Runs (loop a (eqBody a b c)) σ
      (update (update (update σ a []) b (eqTestRes xs ys).1) c (eqTestRes xs ys).2)
      (5 * (xs.length + ys.length) + 10) := by
  intro xs
  induction xs with
  | nil =>
    intro ys σ ha hb hc
    refine (Runs.loopDone ha).of_eq ?_ (by omega)
    simp only [eqTestRes]; prog_ext
  | cons x xs ih =>
    intro ys σ ha hb hc
    have hne : σ a ≠ [] := by simp [ha]
    -- mismatch: one iteration, then exit
    have mm : ∀ n, Runs (eqBody a b c) σ
        (update (update (update σ a []) b []) c (true :: σ c)) n →
        eqTestRes (x :: xs) ys = ([], [true]) → n ≤ 3 * (xs.length + 1 + ys.length) + 7 →
        Runs (loop a (eqBody a b c)) σ
          (update (update (update σ a []) b (eqTestRes (x :: xs) ys).1) c
            (eqTestRes (x :: xs) ys).2) (5 * ((x :: xs).length + ys.length) + 10) := by
      intro n hbody hres hn
      refine (Runs.loopStep hne hbody (Runs.loopDone (by simp [update_of_ne hab,
        update_of_ne hac]))).of_eq ?_ ?_
      · rw [hres]; prog_ext
      · simp only [List.length_cons]; omega
    have hmm := runs_eqMismatch hab hac hbc σ
    rw [ha, hb] at hmm
    -- match: pop both, recurse
    have pp : ∀ y ys', ys = y :: ys' → x = y → Runs (loop a (eqBody a b c)) σ
        (update (update (update σ a []) b (eqTestRes (x :: xs) ys).1) c
            (eqTestRes (x :: xs) ys).2) (5 * ((x :: xs).length + ys.length) + 10) := by
      intro y ys' hys hxy
      subst hys hxy
      have hpp := (runs_pop a σ).seq (runs_pop b _)
      have hrec := ih ys' (update (update σ a (σ a).tail) b
          (update σ a (σ a).tail b).tail) (by simp [ha, update_of_ne hab])
        (by simp [hb, update_of_ne hab.symm]) (by simp [hc, update_of_ne hac.symm,
          update_of_ne hbc.symm])
      have hbody : Runs (eqBody a b c) σ (update (update σ a (σ a).tail) b
          (update σ a (σ a).tail b).tail) 6 := by
        cases x
        · exact (Runs.caseF ha (Runs.caseF hb hpp)).mono (by omega)
        · exact (Runs.caseT ha (Runs.caseT hb hpp)).mono (by omega)
      refine (Runs.loopStep hne hbody hrec).of_eq ?_ ?_
      · simp only [eqTestRes, if_true]; prog_ext
      · simp only [List.length_cons]; omega
    rcases ys with _ | ⟨y, ys'⟩
    · refine mm _ ?_ rfl (le_refl _)
      cases x
      · exact Runs.caseF ha (Runs.caseNil hb (by simpa using hmm))
      · exact Runs.caseT ha (Runs.caseNil hb (by simpa using hmm))
    · by_cases hxy : x = y
      · exact pp y ys' rfl hxy
      · have hres : eqTestRes (x :: xs) (y :: ys') = ([], [true]) := by
          simp [eqTestRes, hxy]
        refine mm _ ?_ hres (le_refl _)
        cases x <;> cases y <;> (try simp at hxy)
        · exact Runs.caseF ha (Runs.caseT hb (by simpa using hmm))
        · exact Runs.caseT ha (Runs.caseF hb (by simpa using hmm))

theorem runs_eqTest {r s f a b c : ℕ} (hd : [r, s, f, a, b, c].Nodup) (σ : Store)
    (ha : σ a = []) (hb : σ b = []) (hc : σ c = []) :
    Runs (eqTest r s f a b c) σ (update σ f (decide (σ r = σ s) :: σ f))
      (21 * ((σ r).length + (σ s).length) + 22) := by
  have hd' := hd
  nodup_ne hd'
  obtain ⟨⟨hrs, hrf, hra, hrb, hrc⟩, ⟨hsf, hsa, hsb, hsc⟩, ⟨hfa, hfb, hfc⟩, ⟨hab, hac⟩, hbc⟩ :=
    hd'
  set xs := σ r
  set ys := σ s
  have h1 := runs_copy (r := r) (s := a) (t := c) (by simp [*]) σ hc
  have h2 := runs_copy (r := s) (s := b) (t := c) (by simp [*])
    (update σ a (σ r ++ σ a)) (by simp [*])
  set σ2 := update (update σ a (σ r ++ σ a)) b
    (update σ a (σ r ++ σ a) s ++ update σ a (σ r ++ σ a) b) with hσ2
  have h3 := runs_eqLoop hab hac hbc xs ys σ2 (by simp [σ2, update_of_ne hab, ha, xs])
    (by simp [σ2, update_of_ne hsa, update_of_ne hab.symm, hb, ys])
    (by simp [σ2, update_of_ne hbc.symm, update_of_ne hac.symm, hc])
  set R := eqTestRes xs ys with hR
  have hRl := eqTestRes_fst_length xs ys
  set σ3 := update (update (update σ2 a []) b R.1) c R.2 with hσ3
  have base : ∀ τ : Store, τ a = [] → τ b = [] → τ c = [] →
      (∀ z, z ≠ a → z ≠ b → z ≠ c → τ z = σ z) → update τ f (decide (xs = ys) :: σ f) =
        update σ f (decide (xs = ys) :: σ f) := by
    intro τ ta tb tc tz
    funext z
    by_cases hzf : z = f
    · subst hzf; simp
    · simp only [update_of_ne hzf]
      by_cases hza : z = a
      · subst hza; rw [ta, ha]
      by_cases hzb : z = b
      · subst hzb; rw [tb, hb]
      by_cases hzc : z = c
      · subst hzc; rw [tc, hc]
      exact tz z hza hzb hzc
  have σ3z : ∀ z, z ≠ a → z ≠ b → z ≠ c → σ3 z = σ z := by
    intro z za zb zc; simp [σ3, σ2, update_of_ne za, update_of_ne zb, update_of_ne zc]
  have σ3f : σ3 f = σ f := σ3z f hfa hfb hfc
  rcases hR1 : R.1 with _ | ⟨y, l⟩
  · -- `b` is empty after the loop: the result is in `c`
    have hpost := eqTestRes_post xs ys hR1
    have h4 : Runs (case b skip (clear b ;; push c true) (clear b ;; push c true)) σ3 σ3 2 :=
      Runs.caseNil (by simp [σ3, update_of_ne hbc, hR1]) (runs_skip _)
    have hcσ3 : σ3 c = R.2 := by simp [σ3]
    rcases eqTestRes_snd_cases xs ys with h2c | h2c
    · have heq : xs = ys := hpost.mp h2c
      have h5 := Runs.caseNil (a := push f true) (b := push f false)
        (c := pop c ;; push f false) (σ := σ3) (by rw [hcσ3, h2c]) (runs_push f true σ3)
      refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).of_eq ?_ ?_
      · rw [σ3f, show true = decide (xs = ys) by simp [heq]]
        exact base _ (by simp [update_of_ne hfa.symm, σ3, update_of_ne hab, update_of_ne hac])
          (by simp [update_of_ne hfb.symm, σ3, hR1, update_of_ne hbc])
          (by simp [update_of_ne hfc.symm, hcσ3]; exact h2c)
          (fun z za zb zc => by simp [update_of_ne zc, σ3z z za zb zc])
      · simp [xs, ys, hc, update_of_ne hac.symm, update_of_ne hsa, update_of_ne hab.symm,
          hb, ha, update_of_ne hra.symm]; omega
    · have hne : xs ≠ ys := fun h => by simp [hpost.mpr h] at h2c
      have h5 := Runs.caseT (a := push f true) (b := push f false)
        (c := pop c ;; push f false) (σ := σ3) (l := []) (by rw [hcσ3, h2c])
        ((runs_pop c σ3).seq (runs_push f false _))
      refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).of_eq ?_ ?_
      · rw [update_of_ne hfc, σ3f, show false = decide (xs = ys) by simp [hne]]
        exact base _ (by simp [update_of_ne hfa.symm, σ3, update_of_ne hab, update_of_ne hac])
          (by simp [update_of_ne hfb.symm, σ3, hR1, update_of_ne hbc])
          (by simp [update_of_ne hfc.symm, hcσ3]; rw [h2c]; rfl)
          (fun z za zb zc => by simp [update_of_ne zc, 
            σ3z z za zb zc])
      · simp [xs, ys, hc, update_of_ne hac.symm, update_of_ne hsa, update_of_ne hab.symm,
          hb, ha, update_of_ne hra.symm]; omega
  · -- `b` is nonempty after the loop: mismatch, `c` becomes `[true]`
    have hR2 : R.2 = [] := eqTestRes_snd xs ys (by rw [hR1]; simp)
    have hne : xs ≠ ys := by
      intro h
      have this : ∀ zs : List Bool, (eqTestRes zs zs).1 = [] := by
        intro zs; induction zs with
        | nil => rfl
        | cons z zs ih => simp [eqTestRes, ih]
      have h' : (eqTestRes xs ys).1 = y :: l := hR1
      rw [h, this] at h'; simp at h'
    have hbσ3 : σ3 b = y :: l := by simp [σ3, update_of_ne hbc, hR1]
    set σ4 := update (update σ3 b []) c (true :: update σ3 b [] c) with hσ4
    have hpb : Runs (clear b ;; push c true) σ3 σ4 (3 * (l.length + 1) + 2) :=
      ((runs_clear b σ3).seq (runs_push c true _)).of_eq rfl (by simp [hbσ3])
    have h4 : Runs (case b skip (clear b ;; push c true) (clear b ;; push c true)) σ3 σ4
        (3 * (l.length + 1) + 2 + 2) := Runs.caseCons hbσ3 (by cases y <;> exact hpb)
    have hcσ4 : σ4 c = [true] := by simp [σ4, σ3, update_of_ne hbc.symm, hR2]
    have h5 := Runs.caseT (a := push f true) (b := push f false)
      (c := pop c ;; push f false) (σ := σ4) (l := []) hcσ4
      ((runs_pop c σ4).seq (runs_push f false _))
    refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).of_eq ?_ ?_
    · have σ4f : σ4 f = σ f := by simp [σ4, update_of_ne hfc, update_of_ne hfb, σ3f]
      rw [update_of_ne hfc, σ4f, show false = decide (xs = ys) by simp [hne]]
      exact base _ (by simp [update_of_ne hfa.symm, σ4, σ3, update_of_ne hab,
          update_of_ne hac])
        (by simp [update_of_ne hfb.symm, σ4, update_of_ne hbc])
        (by simp [update_of_ne hfc.symm, hcσ4])
        (fun z za zb zc => by
          simp [update_of_ne zc, σ4, update_of_ne zb, σ3z z za zb zc])
    · have : l.length + 1 ≤ (σ s).length := by
        have h' : (y :: l).length ≤ ys.length := hR1 ▸ hRl
        simpa [ys] using h'
      simp [xs, ys, hc, update_of_ne hac.symm, update_of_ne hsa, update_of_ne hab.symm,
          hb, ha, update_of_ne hra.symm]; omega

/-! ### Worked example -/

/-- Two copies of `r` in front of `s`; scratch `t`. -/
def dup (r s t : ℕ) : Prog := copy r s t ;; copy r s t

theorem runs_dup {r s t : ℕ} (hd : [r, s, t].Nodup) (σ : Store) (ht : σ t = []) :
    Runs (dup r s t) σ (update σ s (σ r ++ σ r ++ σ s)) (26 * (σ r).length + 4) := by
  have hd' := hd
  nodup_ne hd'
  obtain ⟨⟨hrs, hrt⟩, hst⟩ := hd'
  refine ((runs_copy hd σ ht).seq (runs_copy hd _ ?_)).of_eq ?_ ?_
  · simpa [update_of_ne hst.symm] using ht
  · prog_ext
  · simp [*]; omega

end Prog

end Machine

end MIPStar
