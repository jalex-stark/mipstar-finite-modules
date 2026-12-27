import LeanMipstar.Machine.Defs

/-!
# Structured register programs and their big-step semantics with cost

`Prog` is the structured language in which all programs of the machine layer are written. It
compiles to `Flat` (see `Machine/Compile.lean`) with a step count equal to the cost given here.

* `skip`, `push r b`, `pop r`: as in `Flat` (cost `0`, `1`, `1`).
* `seq p q`: `p` then `q` (cost: sum).
* `case r pNil pF pT`: branch on the head of register `r` (not popped); cost `2 +` branch.
* `loop r body`: while register `r` is nonempty run `body`; each iteration costs `2 +` the body,
  the final test costs `1`.

Everything is in namespace `MIPStar.Machine.Prog` (names there cannot collide with the rest of
the machine layer).

Main results: `Prog.Exec` (semantics), `Prog.Exec.det` (determinism),
`Prog.Exec.writes_eq` (registers outside `writes` are unchanged), `Prog.Exec.frame` (behaviour
depends only on `regs`), `Prog.Exec.rename` (renaming registers commutes with execution).
-/

namespace MIPStar

namespace Machine

/-- Structured register programs. -/
inductive Prog
  /-- Do nothing. -/
  | skip
  /-- Prepend the bit `b` to register `r`. -/
  | push (r : ℕ) (b : Bool)
  /-- Remove the head of register `r` (no effect if empty). -/
  | pop (r : ℕ)
  /-- Run `p`, then `q`. -/
  | seq (p q : Prog)
  /-- Run `pNil`, `pF` or `pT` according as register `r` is empty, has head `false`, or has head
  `true`. The register is not popped. -/
  | case (r : ℕ) (pNil pF pT : Prog)
  /-- While register `r` is nonempty, run `body`. -/
  | loop (r : ℕ) (body : Prog)
  deriving DecidableEq, Repr

namespace Prog

/-- Infix notation for sequencing. -/
infixr:60 " ;; " => Prog.seq

/-- Number of flat instructions emitted by the compiler (without the final `halt`). -/
def codeLen : Prog → ℕ
  | skip => 0
  | push _ _ => 1
  | pop _ => 1
  | seq p q => p.codeLen + q.codeLen
  | case _ a b c => a.codeLen + b.codeLen + c.codeLen + 4
  | loop _ b => b.codeLen + 2

/-- Number of nodes of the syntax tree. -/
def size : Prog → ℕ
  | skip => 1
  | push _ _ => 1
  | pop _ => 1
  | seq p q => p.size + q.size + 1
  | case _ a b c => a.size + b.size + c.size + 1
  | loop _ b => b.size + 1

/-- All registers mentioned by the program. -/
def regs : Prog → Finset ℕ
  | skip => ∅
  | push r _ => {r}
  | pop r => {r}
  | seq p q => p.regs ∪ q.regs
  | case r a b c => insert r (a.regs ∪ b.regs ∪ c.regs)
  | loop r b => insert r b.regs

/-- Registers the program may modify (those pushed or popped). -/
def writes : Prog → Finset ℕ
  | skip => ∅
  | push r _ => {r}
  | pop r => {r}
  | seq p q => p.writes ∪ q.writes
  | case _ a b c => a.writes ∪ b.writes ∪ c.writes
  | loop _ b => b.writes

/-- The largest register index mentioned (`0` if none). -/
def maxReg : Prog → ℕ
  | skip => 0
  | push r _ => r
  | pop r => r
  | seq p q => max p.maxReg q.maxReg
  | case r a b c => max r (max a.maxReg (max b.maxReg c.maxReg))
  | loop r b => max r b.maxReg

/-- Rename the registers of a program by `f`. -/
def rename (f : ℕ → ℕ) : Prog → Prog
  | skip => skip
  | push r b => push (f r) b
  | pop r => pop (f r)
  | seq p q => seq (p.rename f) (q.rename f)
  | case r a b c => case (f r) (a.rename f) (b.rename f) (c.rename f)
  | loop r b => loop (f r) (b.rename f)

theorem writes_subset_regs : ∀ p : Prog, p.writes ⊆ p.regs
  | skip => subset_refl _
  | push _ _ => subset_refl _
  | pop _ => subset_refl _
  | seq p q => Finset.union_subset_union (writes_subset_regs p) (writes_subset_regs q)
  | case _ a b c => (Finset.union_subset_union (Finset.union_subset_union
      (writes_subset_regs a) (writes_subset_regs b)) (writes_subset_regs c)).trans
      (Finset.subset_insert _ _)
  | loop _ b => (writes_subset_regs b).trans (Finset.subset_insert _ _)

theorem mem_regs_le_maxReg : ∀ (p : Prog) {r : ℕ}, r ∈ p.regs → r ≤ p.maxReg
  | skip, _, h => by simp [regs] at h
  | push _ _, _, h => by simp [regs] at h; simp [maxReg, h]
  | pop _, _, h => by simp [regs] at h; simp [maxReg, h]
  | seq p q, _, h => by
    simp only [regs, Finset.mem_union] at h
    rcases h with h | h
    · exact (mem_regs_le_maxReg p h).trans (le_max_left _ _)
    · exact (mem_regs_le_maxReg q h).trans (le_max_right _ _)
  | case r a b c, _, h => by
    simp only [regs, Finset.mem_insert, Finset.mem_union] at h
    simp only [maxReg, le_max_iff]
    rcases h with h | (h | h) | h
    · exact Or.inl h.le
    · exact Or.inr (Or.inl (mem_regs_le_maxReg a h))
    · exact Or.inr (Or.inr (Or.inl (mem_regs_le_maxReg b h)))
    · exact Or.inr (Or.inr (Or.inr (mem_regs_le_maxReg c h)))
  | loop r b, _, h => by
    simp only [regs, Finset.mem_insert] at h
    simp only [maxReg, le_max_iff]
    rcases h with h | h
    · exact Or.inl h.le
    · exact Or.inr (mem_regs_le_maxReg b h)

/-- Big-step semantics with cost: `Exec p σ σ' t` means that `p`, started in store `σ`,
terminates in store `σ'` after exactly `t` steps of its compiled code. -/
inductive Exec : Prog → Store → Store → ℕ → Prop
  | skip (σ : Store) : Exec skip σ σ 0
  | push (r : ℕ) (b : Bool) (σ : Store) :
      Exec (push r b) σ (Function.update σ r (b :: σ r)) 1
  | pop (r : ℕ) (σ : Store) : Exec (pop r) σ (Function.update σ r (σ r).tail) 1
  | seq {p q : Prog} {σ σ₁ σ₂ : Store} {t₁ t₂ : ℕ} :
      Exec p σ σ₁ t₁ → Exec q σ₁ σ₂ t₂ → Exec (seq p q) σ σ₂ (t₁ + t₂)
  | caseNil {r : ℕ} {a b c : Prog} {σ σ' : Store} {t : ℕ} :
      σ r = [] → Exec a σ σ' t → Exec (case r a b c) σ σ' (t + 2)
  | caseF {r : ℕ} {a b c : Prog} {σ σ' : Store} {t : ℕ} {l : List Bool} :
      σ r = false :: l → Exec b σ σ' t → Exec (case r a b c) σ σ' (t + 2)
  | caseT {r : ℕ} {a b c : Prog} {σ σ' : Store} {t : ℕ} {l : List Bool} :
      σ r = true :: l → Exec c σ σ' t → Exec (case r a b c) σ σ' (t + 2)
  | loopDone {r : ℕ} {body : Prog} {σ : Store} : σ r = [] → Exec (loop r body) σ σ 1
  | loopStep {r : ℕ} {body : Prog} {σ σ₁ σ₂ : Store} {t₁ t₂ : ℕ} :
      σ r ≠ [] → Exec body σ σ₁ t₁ → Exec (loop r body) σ₁ σ₂ t₂ →
      Exec (loop r body) σ σ₂ (t₁ + t₂ + 2)

/-- Execution is deterministic: final store and cost are unique. -/
theorem Exec.det {p : Prog} {σ σ₁ σ₂ : Store} {t₁ t₂ : ℕ} (h₁ : Exec p σ σ₁ t₁)
    (h₂ : Exec p σ σ₂ t₂) : σ₁ = σ₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing σ₂ t₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | push => cases h₂; exact ⟨rfl, rfl⟩
  | pop => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h h' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ h'
      exact ⟨rfl, rfl⟩
  | caseNil hr _ ih =>
    cases h₂ with
    | caseNil _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | caseF h' _ => simp [hr] at h'
    | caseT h' _ => simp [hr] at h'
  | caseF hr _ ih =>
    cases h₂ with
    | caseNil h' _ => simp [hr] at h'
    | caseF _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | caseT h' _ => simp [hr] at h'
  | caseT hr _ ih =>
    cases h₂ with
    | caseNil h' _ => simp [hr] at h'
    | caseF h' _ => simp [hr] at h'
    | caseT _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | loopDone hr =>
    cases h₂ with
    | loopDone => exact ⟨rfl, rfl⟩
    | loopStep h' _ _ => exact absurd hr h'
  | loopStep hr _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopDone h' => exact absurd h' hr
    | loopStep _ h h' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ h'
      exact ⟨rfl, rfl⟩

/-- Registers outside `p.writes` are unchanged. -/
theorem Exec.writes_eq {p : Prog} {σ σ' : Store} {t : ℕ} (h : Exec p σ σ' t) {r : ℕ}
    (hr : r ∉ p.writes) : σ' r = σ r := by
  induction h with
  | skip => rfl
  | push r' b σ =>
    simp only [writes, Finset.mem_singleton] at hr
    exact Function.update_of_ne hr _ _
  | pop r' σ =>
    simp only [writes, Finset.mem_singleton] at hr
    exact Function.update_of_ne hr _ _
  | seq _ _ ih₁ ih₂ =>
    simp only [writes, Finset.mem_union, not_or] at hr
    rw [ih₂ hr.2, ih₁ hr.1]
  | caseNil _ _ ih =>
    simp only [writes, Finset.mem_union, not_or] at hr; exact ih hr.1.1
  | caseF _ _ ih =>
    simp only [writes, Finset.mem_union, not_or] at hr; exact ih hr.1.2
  | caseT _ _ ih =>
    simp only [writes, Finset.mem_union, not_or] at hr; exact ih hr.2
  | loopDone _ => rfl
  | loopStep _ _ _ ih₁ ih₂ => rw [ih₂ hr, ih₁ hr]

/-- The store that agrees with `σ` on `S` and with `τ` elsewhere. -/
def mergeOn (S : Finset ℕ) (σ τ : Store) : Store := fun r => if r ∈ S then σ r else τ r

/-- Frame rule (general form): if `p` runs from `σ` to `σ'`, and `τ` agrees with `σ` on a set
`S ⊇ p.regs`, then `p` runs from `τ` in the same time to the store that agrees with `σ'` on `S`
and with `τ` elsewhere. -/
theorem Exec.frameOn {p : Prog} {σ σ' : Store} {t : ℕ} (h : Exec p σ σ' t) {S : Finset ℕ}
    (hS : p.regs ⊆ S) {τ : Store} (hτ : ∀ r ∈ S, τ r = σ r) :
    Exec p τ (mergeOn S σ' τ) t := by
  induction h generalizing τ with
  | skip σ =>
    have : mergeOn S σ τ = τ := by
      funext x; unfold mergeOn; split_ifs with hx
      · exact (hτ x hx).symm
      · rfl
    rw [this]; exact .skip τ
  | push r b σ =>
    have hr : r ∈ S := hS (by simp [regs])
    have : mergeOn S (Function.update σ r (b :: σ r)) τ = Function.update τ r (b :: τ r) := by
      funext x; unfold mergeOn
      by_cases hx : x = r
      · subst hx; simp [hr, hτ x hr]
      · simp only [Function.update_of_ne hx]; split_ifs with h
        · exact (hτ x h).symm
        · rfl
    rw [this]; exact .push r b τ
  | pop r σ =>
    have hr : r ∈ S := hS (by simp [regs])
    have : mergeOn S (Function.update σ r (σ r).tail) τ = Function.update τ r (τ r).tail := by
      funext x; unfold mergeOn
      by_cases hx : x = r
      · subst hx; simp [hr, hτ x hr]
      · simp only [Function.update_of_ne hx]; split_ifs with h
        · exact (hτ x h).symm
        · rfl
    rw [this]; exact .pop r τ
  | @seq p q σ σ₁ σ₂ t₁ t₂ _ _ ih₁ ih₂ =>
    have h1 : p.regs ⊆ S := (Finset.subset_union_left).trans hS
    have h2 : q.regs ⊆ S := (Finset.subset_union_right).trans hS
    have e1 := ih₁ h1 hτ
    have e2 := ih₂ h2 (τ := mergeOn S σ₁ τ) (fun r hr => by simp [mergeOn, hr])
    have : mergeOn S σ₂ (mergeOn S σ₁ τ) = mergeOn S σ₂ τ := by
      funext x; unfold mergeOn; split_ifs <;> rfl
    rw [this] at e2; exact .seq e1 e2
  | @caseNil r a b c σ σ' t hr _ ih =>
    have hrS : r ∈ S := hS (by simp [regs])
    refine .caseNil (by rw [hτ r hrS, hr]) (ih ?_ hτ)
    intro x hx; apply hS; simp [regs, hx]
  | @caseF r a b c σ σ' t l hr _ ih =>
    have hrS : r ∈ S := hS (by simp [regs])
    refine .caseF (by rw [hτ r hrS, hr]) (ih ?_ hτ)
    intro x hx; apply hS; simp [regs, hx]
  | @caseT r a b c σ σ' t l hr _ ih =>
    have hrS : r ∈ S := hS (by simp [regs])
    refine .caseT (by rw [hτ r hrS, hr]) (ih ?_ hτ)
    intro x hx; apply hS; simp [regs, hx]
  | @loopDone r body σ hr =>
    have hrS : r ∈ S := hS (by simp [regs])
    have : mergeOn S σ τ = τ := by
      funext x; unfold mergeOn; split_ifs with hx
      · exact (hτ x hx).symm
      · rfl
    rw [this]; exact .loopDone (by rw [hτ r hrS, hr])
  | @loopStep r body σ σ₁ σ₂ t₁ t₂ hr _ _ ih₁ ih₂ =>
    have hrS : r ∈ S := hS (by simp [regs])
    have hb : body.regs ⊆ S := fun x hx => hS (by simp [regs, hx])
    have e1 := ih₁ hb hτ
    have e2 := ih₂ hS (τ := mergeOn S σ₁ τ) (fun r hr => by simp [mergeOn, hr])
    have : mergeOn S σ₂ (mergeOn S σ₁ τ) = mergeOn S σ₂ τ := by
      funext x; unfold mergeOn; split_ifs <;> rfl
    rw [this] at e2; exact .loopStep (by rw [hτ r hrS]; exact hr) e1 e2

/-- Frame rule: the behaviour of `p` depends only on the registers in `p.regs`. -/
theorem Exec.frame {p : Prog} {σ σ' τ : Store} {t : ℕ} (h : Exec p σ σ' t)
    (hτ : ∀ r ∈ p.regs, τ r = σ r) : Exec p τ (mergeOn p.regs σ' τ) t :=
  h.frameOn (subset_refl _) hτ

/-- `Function.extend f g e` overwritten by a second extension along the same `f`. -/
theorem extend_extend_of_inj {f : ℕ → ℕ} (g h : ℕ → List Bool) (e : Store) :
    Function.extend f g (Function.extend f h e) = Function.extend f g e := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · simp only [Function.extend_def, hb, dif_pos]
  · simp only [Function.extend_def, hb, dif_neg, not_false_eq_true]

/-- Extending `τ ∘ f` along `f` by `τ` gives back `τ`. -/
theorem extend_comp_self_of_inj {f : ℕ → ℕ} (hf : Function.Injective f) (τ : Store) :
    Function.extend f (τ ∘ f) τ = τ := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb; rw [hf.extend_apply]; rfl
  · rw [Function.extend_apply' _ _ _ hb]

/-- Extending `(update τ (f r) v) ∘ f` along `f` by `τ` gives `update τ (f r) v`. -/
theorem extend_comp_update_of_inj {f : ℕ → ℕ} (hf : Function.Injective f) (τ : Store)
    (r : ℕ) (v : List Bool) :
    Function.extend f (Function.update τ (f r) v ∘ f) τ = Function.update τ (f r) v := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb; rw [hf.extend_apply]; rfl
  · rw [Function.extend_apply' _ _ _ hb, Function.update_of_ne]
    rintro rfl; exact hb ⟨r, rfl⟩

/-- Renaming commutes with execution: if `p` runs from `τ ∘ f` to `σ'`, then `p.rename f`
runs from `τ` in the same time, to the store that is `σ'` on the image of `f` (read through
`f`) and `τ` elsewhere (`Function.extend f σ' τ`). -/
theorem Exec.rename {f : ℕ → ℕ} (hf : Function.Injective f) {p : Prog} {σ σ' : Store}
    {t : ℕ} (h : Exec p σ σ' t) {τ : Store} (hτ : τ ∘ f = σ) :
    Exec (p.rename f) τ (Function.extend f σ' τ) t := by
  induction h generalizing τ with
  | skip σ =>
    subst hτ; rw [extend_comp_self_of_inj hf]; exact .skip τ
  | push r b σ =>
    subst hτ
    have : Function.extend f (Function.update (τ ∘ f) r (b :: (τ ∘ f) r)) τ =
        Function.update τ (f r) (b :: τ (f r)) := by
      rw [← Function.update_comp_eq_of_injective τ hf]
      exact extend_comp_update_of_inj hf τ r _
    rw [this]; exact .push (f r) b τ
  | pop r σ =>
    subst hτ
    have : Function.extend f (Function.update (τ ∘ f) r ((τ ∘ f) r).tail) τ =
        Function.update τ (f r) (τ (f r)).tail := by
      rw [← Function.update_comp_eq_of_injective τ hf]
      exact extend_comp_update_of_inj hf τ r _
    rw [this]; exact .pop (f r) τ
  | @seq p q σ σ₁ σ₂ t₁ t₂ _ _ ih₁ ih₂ =>
    have e1 := ih₁ hτ
    have e2 := ih₂ (τ := Function.extend f σ₁ τ) (Function.extend_comp hf _ _)
    rw [extend_extend_of_inj] at e2
    exact .seq e1 e2
  | caseNil hr _ ih =>
    refine .caseNil ?_ (ih hτ)
    rw [← hr, ← hτ]; rfl
  | caseF hr _ ih =>
    exact .caseF (by rw [← hr, ← hτ]; rfl) (ih hτ)
  | caseT hr _ ih =>
    exact .caseT (by rw [← hr, ← hτ]; rfl) (ih hτ)
  | loopDone hr =>
    subst hτ; rw [extend_comp_self_of_inj hf]; exact .loopDone hr
  | @loopStep r body σ σ₁ σ₂ t₁ t₂ hr _ _ ih₁ ih₂ =>
    have e1 := ih₁ hτ
    have e2 := ih₂ (τ := Function.extend f σ₁ τ) (Function.extend_comp hf _ _)
    rw [extend_extend_of_inj] at e2
    refine .loopStep ?_ e1 e2
    rw [← hτ] at hr; exact hr

end Prog

end Machine

end MIPStar
