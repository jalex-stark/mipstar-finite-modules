import LeanMipstar.Diagonal.Serialize

/-!
# Bounded reads of the question and answer registers

In `\label{fig:halt_f}`, the polynomial bound is uniform over all four strings. The initial
conversion to a tuple for the universal interpreter must therefore avoid scanning any of
these registers past the simulation budget.
-/

namespace MIPStar.Diagonal

open Machine Machine.Prog Function

private def tick (r d : ℕ) : Prog :=
  case r skip (pop r ;; push d false) (pop r ;; push d true)

private def stepStore (r d : ℕ) (σ : Store) : Store :=
  update (update σ r ((σ r).drop 1)) d ((σ r).take 1 ++ σ d)

private theorem runs_tick {r d : ℕ} (h : r ≠ d) (σ : Store) :
    Runs (tick r d) σ (stepStore r d σ) 4 := by
  unfold tick stepStore
  cases e : σ r with
  | nil =>
    refine (Runs.caseNil e (runs_skip σ)).of_eq ?_ (by decide)
    prog_ext
  | cons b l =>
    have h' := (runs_pop r σ).seq (runs_push d b _)
    cases b
    · exact (Runs.caseF e h').of_eq (by simp [e, h]) le_rfl
    · exact (Runs.caseT e h').of_eq (by simp [e, h]) le_rfl

private theorem loopStore {f r d : ℕ} (hf : f ≠ r) (hd : f ≠ d) (h : r ≠ d) :
    ∀ (l : List Bool) (σ : Store),
    forBitsFun f (stepStore r d) (stepStore r d) l σ =
    update (update (update σ f []) r ((σ r).drop l.length)) d
      (((σ r).take l.length).reverse ++ σ d)
  | [], σ => by rw [forBitsFun]; prog_ext
  | b :: l, σ => by
    rw [forBitsFun, Bool.cond_self, loopStore hf hd h l]
    have e : ((σ r).take (b :: l).length).reverse =
        ((σ r).drop 1 |>.take l.length).reverse ++ (σ r).take 1 := by
      cases σ r <;> simp
    rw [e, List.append_assoc]
    simp only [stepStore, update_self, update_of_ne hf.symm, update_of_ne hd.symm,
      update_of_ne h, List.drop_drop, List.length_cons, Nat.one_add]
    prog_ext

/-- Consume an arbitrary fuel word, moving at most that many bits of register `r`
onto register `d` in reverse order. Used in `\label{fig:halt_f}`. -/
def collect (f r d : ℕ) : Prog := forBits f (tick r d) (tick r d)

theorem runs_collect {f r d : ℕ} (hf : f ≠ r) (hd : f ≠ d) (h : r ≠ d) (σ : Store) :
    Runs (collect f r d) σ
      (update (update (update σ f []) r ((σ r).drop (σ f).length)) d
        (((σ r).take (σ f).length).reverse ++ σ d)) (9 * (σ f).length + 1) := by
  have e : ∀ τ, stepStore r d τ f = τ f := by intro τ; simp [stepStore, hf, hd]
  exact (runs_forBits (runs_tick h) (runs_tick h) e e σ).of_eq
    (loopStore hf hd h _ _) (by simp [Nat.mul_comm])

/-- Read a bounded prefix and prepend it to the tuple in register 5 in
`\label{fig:halt_f}`. The clock in register 8 is preserved. -/
def readOne (r : ℕ) : Prog :=
  copy 8 6 7 ;; collect 6 r 7 ;; serializeRev 7 5 ;; push 5 true

theorem runs_readOne {r : ℕ} (hr : r < 5) (σ : Store) (h6 : σ 6 = []) (h7 : σ 7 = []) :
    Runs (readOne r) σ (update (update σ r ((σ r).drop (σ 8).length)) 5
      (true :: ((toDat ((σ r).take (σ 8).length)).ser ++ σ 5))) (31 * (σ 8).length + 6) := by
  have hr5 : r ≠ 5 := by omega
  have hr6 : r ≠ 6 := by omega
  have hr7 : r ≠ 7 := by omega
  refine ((runs_copy (r := 8) (s := 6) (t := 7) (by decide) σ h7).seq
    ((runs_collect (d := 7) hr6.symm (by decide) hr7 _).seq
    ((runs_serializeRev (r := 7) (d := 5) (by decide) _).seq (runs_push 5 true _)))).of_eq ?_ ?_
  · simp only [update_self, update_of_ne hr6, h6, List.append_nil, update_idem]
    prog_ext
  · simp [h6, h7, hr6]; omega

/-- Place the four prefixes before the remaining payload in register 5, then free
the clock register for the interpreter of `\label{fig:halt_f}`. -/
def readFour : Prog := readOne 4 ;; readOne 3 ;; readOne 2 ;; readOne 1 ;; clear 8

abbrev Input (α : Type) := List Bool × List Bool × List Bool × List Bool × α

def clipped {α : Type} (l : ℕ) (σ : Store) (a : α) : Input α :=
  ((σ 1).take l, (σ 2).take l, (σ 3).take l, (σ 4).take l, a)

theorem runs_readFour {α : Type} [DEnc α] (a : α) (σ : Store)
    (h0 : σ 0 = []) (h5 : σ 5 = (toDat a).ser) (hs : ∀ i ≥ 6, i ≠ 8 → σ i = []) :
    ∃ τ, Runs readFour σ τ (127 * (σ 8).length + 25) ∧ τ 0 = [] ∧
      τ 5 = (toDat (clipped (σ 8).length σ a)).ser ∧ ∀ i ≥ 6, τ i = [] := by
  have h6 := hs 6 le_rfl (by decide)
  have h7 := hs 7 (by decide) (by decide)
  have a4 := runs_readOne (r := 4) (by decide) σ h6 h7
  refine ⟨_, (a4.seq ((runs_readOne (r := 3) (by decide) _ ?_ ?_).seq
    ((runs_readOne (r := 2) (by decide) _ ?_ ?_).seq
    ((runs_readOne (r := 1) (by decide) _ ?_ ?_).seq (runs_clear 8 _))))).mono ?_, ?_, ?_, ?_⟩
  · simp [h6]
  · simp [h7]
  · simp [h6]
  · simp [h7]
  · simp [h6]
  · simp [h7]
  · simp; omega
  · simp [h0]
  · simp [h5, clipped]
  intro i hi
  have hi' : i ≠ 5 := by omega
  have h1 : i ≠ 1 := by omega
  have h2 : i ≠ 2 := by omega
  have h3 : i ≠ 3 := by omega
  have h4 : i ≠ 4 := by omega
  by_cases he : i = 8
  · subst i; exact update_self ..
  · simp [he, hi', h1, h2, h3, h4, hs i hi he]

end MIPStar.Diagonal
