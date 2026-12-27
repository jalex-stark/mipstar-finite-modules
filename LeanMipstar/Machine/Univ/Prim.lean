import LeanMipstar.Machine.Lib0

/-!
# Primitive recursive functions are computed by structured programs

Numbers are represented in **unary**: `n` is the list of `n` copies of `true` (`Univ.unary`).
A program family `P : (Fin n → ℕ) → ℕ → ℕ → Prog` *computes* `f : List.Vector ℕ n → ℕ` with
work width `w` (`Univ.Computes`) if, for input registers `ins`, an output register `o` and a
base `b` with all of `ins`, `o` below `b`: started on any store holding the inputs in unary in
`ins`, with `o` empty and the work registers `[b, b + w)` empty, `P ins o b` terminates with
`unary (f v)` in `o`, and every register outside `[b, b + w)` other than `o` unchanged
(work registers are left dirty).

Main result: `Univ.Computes.of_primrec'` (by induction on `Nat.Primrec'`, the vector form of
primitive recursion, so that no pairing function is needed).
-/

namespace MIPStar

namespace Machine

namespace Univ

open Prog Function

/-- Unary representation of a natural number: `n` copies of `true`. -/
def unary (n : ℕ) : List Bool := List.replicate n true

@[simp] theorem unary_zero : unary 0 = [] := rfl

theorem unary_succ (n : ℕ) : unary (n + 1) = true :: unary n := rfl

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := List.length_replicate

theorem reverse_unary (n : ℕ) : (unary n).reverse = unary n := List.reverse_replicate

/-- `p` terminates from `σ` in the store `σ'` (cost forgotten). -/
def Ex (p : Prog) (σ σ' : Store) : Prop := ∃ t, Exec p σ σ' t

theorem Ex.seq {p q : Prog} {σ σ₁ σ₂ : Store} (h₁ : Ex p σ σ₁) (h₂ : Ex q σ₁ σ₂) :
    Ex (p ;; q) σ σ₂ :=
  let ⟨_, e₁⟩ := h₁; let ⟨_, e₂⟩ := h₂; ⟨_, e₁.seq e₂⟩

theorem Ex.det {p : Prog} {σ σ₁ σ₂ : Store} (h₁ : Ex p σ σ₁) (h₂ : Ex p σ σ₂) : σ₁ = σ₂ :=
  let ⟨_, e₁⟩ := h₁; let ⟨_, e₂⟩ := h₂; (e₁.det e₂).1

theorem Ex.of_seq {p q : Prog} {σ σ₂ : Store} (h : Ex (p ;; q) σ σ₂) :
    ∃ σ₁, Ex p σ σ₁ ∧ Ex q σ₁ σ₂ := by
  obtain ⟨t, e⟩ := h
  cases e with
  | seq e₁ e₂ => exact ⟨_, ⟨_, e₁⟩, ⟨_, e₂⟩⟩

theorem ex_of_runs {p : Prog} {σ σ' : Store} {n : ℕ} (h : Runs p σ σ' n) : Ex p σ σ' :=
  let ⟨t, _, e⟩ := h; ⟨t, e⟩

/-- Loop rule with an invariant and a variant, without costs. -/
theorem Ex.loop {r : ℕ} {body : Prog} (I : Store → Prop) (V : Store → ℕ)
    (h : ∀ σ, I σ → σ r ≠ [] → ∃ σ', Ex body σ σ' ∧ I σ' ∧ V σ' < V σ) :
    ∀ σ, I σ → ∃ σ', Ex (loop r body) σ σ' ∧ I σ' ∧ σ' r = [] := by
  intro σ
  induction hk : V σ using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
    intro hI
    by_cases hr : σ r = []
    · exact ⟨σ, ⟨1, .loopDone hr⟩, hI, hr⟩
    · obtain ⟨σ₁, ⟨t₁, e₁⟩, hI₁, hV⟩ := h σ hI hr
      obtain ⟨σ₂, ⟨t₂, e₂⟩, hI₂, hr₂⟩ := ih (V σ₁) (hk ▸ hV) σ₁ rfl hI₁
      exact ⟨σ₂, ⟨_, .loopStep hr e₁ e₂⟩, hI₂, hr₂⟩

/-! ### Clearing a range of registers -/

/-- Empty the registers `a, a + 1, …, a + k - 1`. -/
def clearRange (a : ℕ) : ℕ → Prog
  | 0 => .skip
  | k + 1 => clear a ;; clearRange (a + 1) k

/-- The store `σ` with registers `[a, a + k)` emptied. -/
def wipe (a k : ℕ) (σ : Store) : Store := fun r => if a ≤ r ∧ r < a + k then [] else σ r

theorem ex_clearRange (a k : ℕ) (σ : Store) : Ex (clearRange a k) σ (wipe a k σ) := by
  induction k generalizing a σ with
  | zero =>
    have : wipe a 0 σ = σ := by funext r; unfold wipe; rw [if_neg (by omega)]
    rw [this]; exact ⟨0, .skip σ⟩
  | succ k ih =>
    have h1 := ex_of_runs (runs_clear a σ)
    have h2 := ih (a + 1) (update σ a [])
    have : wipe (a + 1) k (update σ a []) = wipe a (k + 1) σ := by
      funext r; unfold wipe
      by_cases hr : r = a
      · subst hr; simp
      · rw [update_of_ne hr]
        by_cases h : a + 1 ≤ r ∧ r < a + 1 + k
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    rw [this] at h2; exact h1.seq h2

theorem mem_regs_clearRange {a k r : ℕ} : r ∈ (clearRange a k).regs ↔ a ≤ r ∧ r < a + k := by
  induction k generalizing a with
  | zero => simp only [clearRange, regs, Finset.notMem_empty, false_iff]; omega
  | succ k ih =>
    simp only [clearRange, regs, clear, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, or_self, ih]
    omega

/-! ### Specification of number-computing program families -/

/-- `P` computes `f` with work width `w` (see the module docstring). -/
def Computes {n : ℕ} (f : List.Vector ℕ n → ℕ) (w : ℕ) (P : (Fin n → ℕ) → ℕ → ℕ → Prog) :
    Prop :=
  ∀ (ins : Fin n → ℕ) (o b : ℕ), (∀ i, ins i < b) → o < b → (∀ i, ins i ≠ o) →
  ∀ (σ : Store) (v : List.Vector ℕ n), (∀ i, σ (ins i) = unary (v.get i)) → σ o = [] →
    (∀ r, b ≤ r → r < b + w → σ r = []) →
    ∃ σ', Ex (P ins o b) σ σ' ∧ σ' o = unary (f v) ∧
      ∀ r, r ≠ o → (r < b ∨ b + w ≤ r) → σ' r = σ r

theorem Computes.mono {n : ℕ} {f : List.Vector ℕ n → ℕ} {w w' : ℕ}
    {P : (Fin n → ℕ) → ℕ → ℕ → Prog} (h : Computes f w P) (hw : w ≤ w') : Computes f w' P := by
  intro ins o b hi ho hio σ v hv hσo hs
  obtain ⟨σ', e, h1, h2⟩ := h ins o b hi ho hio σ v hv hσo (fun r h1 h2 => hs r h1 (by omega))
  exact ⟨σ', e, h1, fun r hr hr' => h2 r hr (by omega)⟩

theorem nodup3 {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c].Nodup := by
  simp [hab, hac, hbc]

/-- Copying a unary input into an empty output register, then pushing `extra` more `true`s. -/
theorem ex_copy_unary {r o t : ℕ} (hd : [r, o, t].Nodup) (σ : Store) (ht : σ t = [])
    (ho : σ o = []) : Ex (copy r o t) σ (update σ o (σ r)) := by
  have := ex_of_runs (runs_copy hd σ ht)
  rwa [ho, List.append_nil] at this

theorem computes_zero : Computes (n := 0) (fun _ => 0) 0 (fun _ _ _ => .skip) := by
  intro ins o b _ _ _ σ v _ hσo _
  exact ⟨σ, ⟨0, .skip σ⟩, hσo, fun _ _ _ => rfl⟩

theorem computes_succ :
    Computes (n := 1) (fun v => v.head.succ) 1
      (fun ins o b => copy (ins 0) o b ;; push o true) := by
  intro ins o b hi ho hio σ v hv hσo hs
  have hd : [ins 0, o, b].Nodup := by
    have := hi 0; have := hio 0
    exact nodup3 (by omega) (by omega) (by omega)
  have h1 := ex_copy_unary hd σ (hs b le_rfl (by omega)) hσo
  refine ⟨_, h1.seq ⟨1, .push o true _⟩, ?_, fun r hr _ => ?_⟩
  · simp [hv 0, List.Vector.get_zero, unary_succ]
  · simp [update_of_ne hr]

theorem computes_get {n : ℕ} (i : Fin n) :
    Computes (fun v => v.get i) 1 (fun ins o b => copy (ins i) o b) := by
  intro ins o b hi ho hio σ v hv hσo hs
  have hd : [ins i, o, b].Nodup := by
    have := hi i; have := hio i
    exact nodup3 (by omega) (by omega) (by omega)
  refine ⟨_, ex_copy_unary hd σ (hs b le_rfl (by omega)) hσo, ?_, fun r hr _ => ?_⟩
  · simp [hv i]
  · simp [update_of_ne hr]

/-! ### Composition -/

/-- `Q 0 ;; Q 1 ;; … ;; Q (k - 1)`. -/
def seqN (Q : ℕ → Prog) : ℕ → Prog
  | 0 => .skip
  | k + 1 => seqN Q k ;; Q k

theorem computes_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ}
    {wf : ℕ} {Pf : (Fin n → ℕ) → ℕ → ℕ → Prog} (hf : Computes f wf Pf) {W : ℕ}
    {Pg : Fin n → (Fin m → ℕ) → ℕ → ℕ → Prog} (hg : ∀ i, Computes (g i) W (Pg i)) :
    Computes (fun a => f (List.Vector.ofFn fun i => g i a)) (n + W + wf)
      (fun ins o b => seqN (fun j => if h : j < n then
          clearRange (b + n) W ;; Pg ⟨j, h⟩ ins (b + j) (b + n) else .skip) n ;;
        Pf (fun i => b + i) o (b + n + W)) := by
  intro ins o b hi ho hio σ v hv hσo hs
  -- the first `k` values are computed into `b, b + 1, …`
  have key : ∀ k ≤ n, ∃ τ, Ex (seqN (fun j => if h : j < n then
          clearRange (b + n) W ;; Pg ⟨j, h⟩ ins (b + j) (b + n) else .skip) k) σ τ ∧
        (∀ j (hj : j < n), τ (b + j) = if j < k then unary (g ⟨j, hj⟩ v) else []) ∧
        ∀ r, ¬ (b ≤ r ∧ r < b + n + W) → τ r = σ r := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨σ, ⟨0, .skip σ⟩, fun j hj => by simp [hs (b + j) (by omega) (by omega)],
        fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨τ, e, hτ1, hτ2⟩ := ih (by omega)
      have e1 := ex_clearRange (b + n) W τ
      set τ1 := wipe (b + n) W τ with hτ1def
      have hins : ∀ i, τ1 (ins i) = unary (v.get i) := by
        intro i; have := hi i
        simp only [τ1, wipe]; rw [if_neg (by omega), hτ2 _ (by omega), hv i]
      have hout : τ1 (b + k) = [] := by
        simp only [τ1, wipe]; rw [if_neg (by omega), hτ1 k hk, if_neg (by omega)]
      obtain ⟨τ2, e2, h21, h22⟩ := hg ⟨k, hk⟩ ins (b + k) (b + n)
        (fun i => by have := hi i; omega) (by omega) (fun i => by have := hi i; omega)
        τ1 v hins hout (fun r h1 h2 => by simp only [τ1, wipe]; rw [if_pos ⟨h1, h2⟩])
      refine ⟨τ2, e.seq (by dsimp only; rw [dif_pos (show k < n from hk)]; exact e1.seq e2), ?_, ?_⟩
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; rw [h21, if_pos (by omega)]
        · rw [h22 _ (by omega) (by omega)]
          simp only [τ1, wipe]; rw [if_neg (by omega), hτ1 j hj]
          by_cases hj' : j < k
          · rw [if_pos hj', if_pos (by omega)]
          · rw [if_neg hj', if_neg (by omega)]
      · intro r hr
        rw [h22 _ (by omega) (by omega)]
        simp only [τ1, wipe]; rw [if_neg (by omega), hτ2 r hr]
  obtain ⟨τ, e, hτ1, hτ2⟩ := key n le_rfl
  obtain ⟨σ', e', h1, h2⟩ := hf (fun i => b + i) o (b + n + W)
    (fun i => by have := i.2; dsimp only; omega) (by omega)
    (fun i => by dsimp only; omega) τ (List.Vector.ofFn fun i => g i v)
    (fun i => by rw [hτ1 i i.2, if_pos i.2, List.Vector.get_ofFn])
    (by rw [hτ2 o (by omega), hσo])
    (fun r h1 h2 => by rw [hτ2 r (by omega)]; exact hs r (by omega) (by omega))
  refine ⟨σ', e.seq e', h1, fun r hr hr' => ?_⟩
  rw [h2 r hr (by omega), hτ2 r (by omega)]

/-! ### Primitive recursion -/

/-- The input registers of the step function in `computes_prec`. -/
def precIns {n : ℕ} (ins : Fin (n + 1) → ℕ) (b : ℕ) : Fin (n + 2) → ℕ :=
  Fin.cons (b + 1) (Fin.cons (b + 2) (fun i => ins i.succ) : Fin (n + 1) → ℕ)

/-- The loop body in `computes_prec`. -/
def precBody {n : ℕ} (Pg : (Fin (n + 2) → ℕ) → ℕ → ℕ → Prog) (wf wg : ℕ)
    (ins : Fin (n + 1) → ℕ) (b : ℕ) : Prog :=
  pop b ;; clearRange (b + 5 + wf) wg ;; Pg (precIns ins b) (b + 3) (b + 5 + wf) ;;
    clear (b + 2) ;; move (b + 3) (b + 2) (b + 4) ;; push (b + 1) true

/-- The program for primitive recursion: counter copy in `b`, the index in `b + 1`, the
accumulator in `b + 2`, the new value in `b + 3`, scratch `b + 4`. -/
def precProg {n : ℕ} (Pf : (Fin n → ℕ) → ℕ → ℕ → Prog) (Pg : (Fin (n + 2) → ℕ) → ℕ → ℕ → Prog)
    (wf wg : ℕ) (ins : Fin (n + 1) → ℕ) (o b : ℕ) : Prog :=
  copy (ins 0) b (b + 4) ;; Pf (fun i => ins i.succ) (b + 2) (b + 5) ;;
    loop b (precBody Pg wf wg ins b) ;; move (b + 2) o (b + 4)

theorem computes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    {wf wg : ℕ} {Pf : (Fin n → ℕ) → ℕ → ℕ → Prog} {Pg : (Fin (n + 2) → ℕ) → ℕ → ℕ → Prog}
    (hf : Computes f wf Pf) (hg : Computes g wg Pg) :
    Computes (fun v : List.Vector ℕ (n + 1) =>
        v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) (5 + wf + wg)
      (precProg Pf Pg wf wg) := by
  intro ins o b hi ho hio σ v hv hσo hs
  set x := v.head with hx
  let h : ℕ → ℕ := fun k => Nat.rec (f v.tail) (fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) k
  have hw : ∀ r, b ≤ r → r < b + (5 + wf + wg) → σ r = [] := hs
  -- step 1: copy the counter
  have hd : [ins 0, b, b + 4].Nodup := by
    have := hi 0
    exact nodup3 (by omega) (by omega) (by omega)
  have e0 := ex_copy_unary hd σ (hw _ (by omega) (by omega)) (hw _ le_rfl (by omega))
  set τ0 := update σ b (σ (ins 0)) with hτ0
  have hτ0o : ∀ r, r ≠ b → τ0 r = σ r := fun r hr => update_of_ne hr _ _
  -- step 2: the initial value
  obtain ⟨τ1, e1, h11, h12⟩ := hf (fun i => ins i.succ) (b + 2) (b + 5)
    (fun i => by have := hi i.succ; dsimp only; omega) (by omega)
    (fun i => by have := hi i.succ; dsimp only; omega)
    τ0 v.tail (fun i => by
      have := hi i.succ
      dsimp only
      rw [hτ0o _ (by omega), hv, List.Vector.get_tail_succ])
    (by rw [hτ0o _ (by omega)]; exact hw _ (by omega) (by omega))
    (fun r h1 h2 => by rw [hτ0o _ (by omega)]; exact hw _ (by omega) (by omega))
  -- the loop invariant
  let I : Store → Prop := fun τ => ∃ k, k ≤ x ∧ τ b = unary (x - k) ∧ τ (b + 1) = unary k ∧
    τ (b + 2) = unary (h k) ∧ τ (b + 3) = [] ∧ τ (b + 4) = [] ∧
    ∀ r, ¬ (b ≤ r ∧ r < b + (5 + wf + wg)) → τ r = σ r
  have hI1 : I τ1 := by
    refine ⟨0, Nat.zero_le _, ?_, ?_, h11, ?_, ?_, fun r hr => ?_⟩
    · rw [h12 _ (by omega) (by omega), hτ0, update_self, hv 0, List.Vector.get_zero,
        Nat.sub_zero]
    · rw [h12 _ (by omega) (by omega), hτ0o _ (by omega)]; exact hw _ (by omega) (by omega)
    · rw [h12 _ (by omega) (by omega), hτ0o _ (by omega)]; exact hw _ (by omega) (by omega)
    · rw [h12 _ (by omega) (by omega), hτ0o _ (by omega)]; exact hw _ (by omega) (by omega)
    · rw [h12 _ (by omega) (by omega), hτ0o _ (by omega)]
  have hstep : ∀ τ, I τ → τ b ≠ [] →
      ∃ τ', Ex (precBody Pg wf wg ins b) τ τ' ∧ I τ' ∧ (τ' b).length < (τ b).length := by
    rintro τ ⟨k, hk, hb, h1, h2, h3, h4, hout⟩ hne
    have hkx : k < x := by
      by_contra hc; rw [hb, show x - k = 0 by omega] at hne; exact hne rfl
    have ea := ex_of_runs (runs_pop b τ)
    set τa := update τ b (τ b).tail with hτa
    have ha : ∀ r, r ≠ b → τa r = τ r := fun r hr => update_of_ne hr _ _
    have eb := ex_clearRange (b + 5 + wf) wg τa
    set τb := wipe (b + 5 + wf) wg τa with hτb
    have hbv : ∀ r, ¬ (b + 5 + wf ≤ r ∧ r < b + 5 + wf + wg) → τb r = τa r := by
      intro r hr; simp only [τb, wipe]; rw [if_neg hr]
    obtain ⟨τc, ec, hc1, hc2⟩ := hg (precIns ins b) (b + 3) (b + 5 + wf)
      (fun i => by
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;>
          simp [precIns] <;> (try have := hi l.succ) <;> omega)
      (by omega)
      (fun i => by
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;>
          simp [precIns] <;> (try have := hi l.succ) <;> omega)
      τb (k ::ᵥ h k ::ᵥ v.tail)
      (fun i => by
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
        · simp only [precIns, Fin.cons_zero, List.Vector.get_cons_zero]
          rw [hbv _ (by omega), ha _ (by omega), h1]
        · simp only [precIns, Fin.cons_succ, Fin.cons_zero, List.Vector.get_cons_succ,
            List.Vector.get_cons_zero]
          rw [hbv _ (by omega), ha _ (by omega), h2]
        · have := hi l.succ
          simp only [precIns, Fin.cons_succ, List.Vector.get_cons_succ,
            List.Vector.get_tail_succ]
          rw [hbv _ (by omega), ha _ (by omega), hout _ (by omega), hv])
      (by rw [hbv _ (by omega), ha _ (by omega), h3])
      (fun r h1 h2 => by simp only [τb, wipe]; rw [if_pos ⟨h1, h2⟩])
    have hcv : ∀ r, r ≠ b + 3 → r < b + 5 + wf → τc r = τ r ∨ r = b := by
      intro r hr hr'
      rw [hc2 r hr (by omega), hbv r (by omega)]
      by_cases hrb : r = b
      · exact Or.inr hrb
      · exact Or.inl (ha r hrb)
    have ed := ex_of_runs (runs_clear (b + 2) τc)
    have hd' : [b + 3, b + 2, b + 4].Nodup := by
      exact nodup3 (by omega) (by omega) (by omega)
    have h4c : τc (b + 4) = τ (b + 4) := by
      rcases hcv (b + 4) (by omega) (by omega) with h | h
      · exact h
      · omega
    have ee := ex_of_runs (runs_move hd' (update τc (b + 2) []) (by
      rw [update_of_ne (by omega), h4c, h4]))
    have ef : ∀ τ', Ex (push (b + 1) true) τ' (update τ' (b + 1) (true :: τ' (b + 1))) :=
      fun τ' => ⟨1, .push (b + 1) true τ'⟩
    refine ⟨_, ea.seq (eb.seq (ec.seq (ed.seq (ee.seq (ef _))))), ⟨k + 1, by omega, ?_, ?_, ?_, ?_,
      ?_, fun r hr => ?_⟩, ?_⟩
    · simp only [update_apply, show b ≠ b + 1 by omega, show b ≠ b + 2 by omega,
        show b ≠ b + 3 by omega, if_false]
      rw [hc2 _ (by omega) (by omega), hbv _ (by omega), hτa, update_self, hb]
      rw [show x - k = (x - (k + 1)) + 1 by omega, unary_succ]; rfl
    · simp only [update_self]
      rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]
      rcases hcv (b + 1) (by omega) (by omega) with h | h
      · rw [h, h1, unary_succ]
      · omega
    · rw [update_of_ne (by omega), update_self, update_of_ne (by omega), update_self, hc1,
        List.append_nil]
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
        update_of_ne (by omega), h4c, h4]
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
        update_of_ne (by omega), hc2 _ (by omega) (by omega), hbv _ (by omega),
        ha _ (by omega), hout r hr]
    · simp only [update_apply, show b ≠ b + 1 by omega, show b ≠ b + 2 by omega,
        show b ≠ b + 3 by omega, if_false]
      rw [hc2 _ (by omega) (by omega), hbv _ (by omega), hτa, update_self, hb]
      simp only [unary, List.tail_replicate, List.length_replicate]; omega
  obtain ⟨τ2, e2, ⟨k, hk, hb2, -, h22, -, h24, hout2⟩, hfin⟩ :=
    Ex.loop I (fun τ => (τ b).length) hstep τ1 hI1
  have hkx : k = x := by
    rw [hb2] at hfin; have := congrArg List.length hfin; simp at this; omega
  subst hkx
  have hd3 : [b + 2, o, b + 4].Nodup := by
    exact nodup3 (by omega) (by omega) (by omega)
  have e3 := ex_of_runs (runs_move hd3 τ2 h24)
  refine ⟨_, e0.seq (e1.seq (e2.seq e3)), ?_, fun r hr hr' => ?_⟩
  · rw [update_self, h22, hout2 o (by omega), hσo, List.append_nil]
  · rw [update_of_ne hr, update_of_ne (by omega), hout2 r (by omega)]

/-- **Every primitive recursive function (vector form) is computed by a program family.** -/
theorem Computes.of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∃ w P, Computes f w P := by
  induction hf with
  | zero => exact ⟨_, _, computes_zero⟩
  | succ => exact ⟨_, _, computes_succ⟩
  | get i => exact ⟨_, _, computes_get i⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨wf, Pf, hf⟩ := ihf
    choose wg Pg hg using ihg
    exact ⟨_, _, computes_comp hf (W := Finset.univ.sup wg)
      (fun i => (hg i).mono (Finset.le_sup (Finset.mem_univ i)))⟩
  | prec _ _ ihf ihg =>
    obtain ⟨wf, Pf, hf⟩ := ihf
    obtain ⟨wg, Pg, hg⟩ := ihg
    exact ⟨_, _, computes_prec hf hg⟩

end Univ

end Machine

end MIPStar
