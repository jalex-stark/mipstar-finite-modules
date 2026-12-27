import LeanMipstar.Machine.PolyDefs
import LeanMipstar.Machine.Lib0

/-!
# Polynomial-time functions: groundwork

* `Dat.ser_length`, `Dat.ser_append_inj` (the preorder code is prefix-free), `Dat.ser_injective`.
* `dsize` simp lemmas for every `DEnc` instance (`dsize_pair`, `dsize_cons`, ...).
* Polynomial bounds: `PolyBdd t` (for `t : ℕ → ℕ`) and `PolyBound g` (for `g : α → ℕ`, bounded
  by a polynomial in `dsize`), closed under constants, `+`, `*`, composition, monotone weakening.
* `ProgComputes p f T`: the program `p` computes `f` within time `T x` (the body of `PolyTime`
  with an arbitrary time bound), `PolyTime.iff_computes`, `PolyTime.of_computes`.
* `ProgComputes.rename`: running a witness on renamed (e.g. shifted) registers.
* `PolyTime.size_le`: output sizes are polynomially bounded.
-/

namespace MIPStar

namespace Machine

open Function Prog

namespace Dat

@[simp] theorem ser_nil : Dat.nil.ser = [false] := rfl

@[simp] theorem ser_cons (a b : Dat) : (Dat.cons a b).ser = true :: (a.ser ++ b.ser) := rfl

@[simp] theorem size_nil : Dat.nil.size = 1 := rfl

@[simp] theorem size_cons (a b : Dat) : (Dat.cons a b).size = a.size + b.size + 1 := rfl

/-- The serialization has length `size`. -/
@[simp] theorem ser_length : ∀ d : Dat, d.ser.length = d.size
  | nil => rfl
  | cons a b => by
    simp only [ser_cons, List.length_cons, List.length_append, ser_length a, ser_length b,
      size_cons]

theorem size_pos (d : Dat) : 0 < d.size := by cases d <;> simp

/-- The preorder code is prefix-free. -/
theorem ser_append_inj : ∀ {a b : Dat} {l l' : List Bool}, a.ser ++ l = b.ser ++ l' →
    a = b ∧ l = l'
  | nil, nil, l, l', h => by simpa using h
  | nil, cons _ _, _, _, h => by simp at h
  | cons _ _, nil, _, _, h => by simp at h
  | cons a₁ a₂, cons b₁ b₂, l, l', h => by
    simp only [ser_cons, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := ser_append_inj h
    obtain ⟨h3, h4⟩ := ser_append_inj h2
    exact ⟨by rw [h1, h3], h4⟩

theorem ser_injective : Function.Injective Dat.ser := fun a b h =>
  (ser_append_inj (l := []) (l' := []) (by simpa using h)).1

end Dat

section dsize

variable {α β : Type*} [DEnc α] [DEnc β]

theorem toDat_inj {x y : α} : toDat x = toDat y ↔ x = y := DEnc.toDat_injective.eq_iff

@[simp] theorem toDat_dat (d : Dat) : toDat d = d := rfl
@[simp] theorem toDat_unit (u : Unit) : toDat u = Dat.nil := rfl
@[simp] theorem toDat_false : toDat false = Dat.nil := rfl
@[simp] theorem toDat_true : toDat true = Dat.cons .nil .nil := rfl
@[simp] theorem toDat_pair (a : α) (b : β) : toDat (a, b) = Dat.cons (toDat a) (toDat b) := rfl
@[simp] theorem toDat_listNil : toDat ([] : List α) = Dat.nil := rfl
@[simp] theorem toDat_listCons (a : α) (l : List α) :
    toDat (a :: l) = Dat.cons (toDat a) (toDat l) := rfl
@[simp] theorem toDat_none : toDat (none : Option α) = Dat.nil := rfl
@[simp] theorem toDat_some (a : α) : toDat (some a) = Dat.cons (toDat a) .nil := rfl
@[simp] theorem toDat_inl (a : α) : toDat (Sum.inl a : α ⊕ β) = Dat.cons .nil (toDat a) := rfl
@[simp] theorem toDat_inr (b : β) :
    toDat (Sum.inr b : α ⊕ β) = Dat.cons (.cons .nil .nil) (toDat b) := rfl
theorem toDat_nat (n : ℕ) : toDat n = toDat (Nat.bits n) := rfl

@[simp] theorem dsize_dat (d : Dat) : dsize d = d.size := rfl
@[simp] theorem dsize_unit (u : Unit) : dsize u = 1 := rfl
@[simp] theorem dsize_false : dsize false = 1 := rfl
@[simp] theorem dsize_true : dsize true = 3 := rfl
@[simp] theorem dsize_pair (a : α) (b : β) : dsize (a, b) = dsize a + dsize b + 1 := rfl
@[simp] theorem dsize_listNil : dsize ([] : List α) = 1 := rfl
@[simp] theorem dsize_listCons (a : α) (l : List α) :
    dsize (a :: l) = dsize a + dsize l + 1 := rfl
@[simp] theorem dsize_none : dsize (none : Option α) = 1 := rfl
@[simp] theorem dsize_some (a : α) : dsize (some a) = dsize a + 2 := rfl
@[simp] theorem dsize_inl (a : α) : dsize (Sum.inl a : α ⊕ β) = dsize a + 2 := by
  simp only [dsize, toDat_inl, Dat.size_cons, Dat.size_nil]; omega
@[simp] theorem dsize_inr (b : β) : dsize (Sum.inr b : α ⊕ β) = dsize b + 4 := by
  simp only [dsize, toDat_inr, Dat.size_cons, Dat.size_nil]; omega
theorem dsize_nat (n : ℕ) : dsize n = dsize (Nat.bits n) := rfl

theorem dsize_pos (x : α) : 0 < dsize x := Dat.size_pos _

@[simp] theorem length_ser_toDat (x : α) : (toDat x).ser.length = dsize x := Dat.ser_length _

theorem dsize_list (l : List α) : dsize l = (l.map fun x => dsize x + 1).sum + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; omega

theorem length_lt_dsize (l : List α) : l.length < dsize l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, dsize_listCons]; omega

theorem dsize_lt_of_mem {l : List α} {x : α} (h : x ∈ l) : dsize x < dsize l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [dsize_listCons]; omega
    · have := ih h; simp only [dsize_listCons]; omega

theorem ser_toDat_inj {x y : α} {l l' : List Bool} (h : (toDat x).ser ++ l = (toDat y).ser ++ l') :
    x = y ∧ l = l' :=
  let ⟨h1, h2⟩ := Dat.ser_append_inj h; ⟨DEnc.toDat_injective h1, h2⟩

end dsize

/-! ### Polynomial bounds -/

/-- `t` is bounded by a polynomial. -/
def PolyBdd (t : ℕ → ℕ) : Prop := ∃ c, ∀ s, t s ≤ c * (s + 1) ^ c

/-- `g` is bounded by a polynomial in the size of its argument. -/
def PolyBound {α : Type*} [DEnc α] (g : α → ℕ) : Prop := ∃ c, ∀ x, g x ≤ c * (dsize x + 1) ^ c

/-- The basic monotonicity of `c * (s + 1) ^ c` in `c` and `s`. -/
theorem poly_mono {c d s t : ℕ} (hcd : c ≤ d) (hst : s ≤ t) :
    c * (s + 1) ^ c ≤ d * (t + 1) ^ d :=
  Nat.mul_le_mul hcd ((Nat.pow_le_pow_left (by omega) c).trans
    (Nat.pow_le_pow_right (by omega) hcd))

theorem poly_add (c₁ c₂ : ℕ) : ∀ s, c₁ * (s + 1) ^ c₁ + c₂ * (s + 1) ^ c₂ ≤
    (c₁ + c₂) * (s + 1) ^ (c₁ + c₂) := fun s => by
  rw [add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))

theorem poly_mul (c₁ c₂ : ℕ) : ∀ s, c₁ * (s + 1) ^ c₁ * (c₂ * (s + 1) ^ c₂) ≤
    (c₁ * c₂ + c₁ + c₂) * (s + 1) ^ (c₁ * c₂ + c₁ + c₂) := fun s => by
  have : c₁ * (s + 1) ^ c₁ * (c₂ * (s + 1) ^ c₂) = c₁ * c₂ * (s + 1) ^ (c₁ + c₂) := by
    rw [pow_add]; ring
  rw [this]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem poly_comp (c d : ℕ) : ∃ C, ∀ s a, a ≤ d * (s + 1) ^ d → c * (a + 1) ^ c ≤
    C * (s + 1) ^ C := by
  refine ⟨c * (d + 1) ^ c + d * c, fun s a ha => ?_⟩
  have h1 : a + 1 ≤ (d + 1) * (s + 1) ^ d := by
    have : 1 ≤ (s + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc c * (a + 1) ^ c ≤ c * ((d + 1) * (s + 1) ^ d) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 c)
    _ = c * (d + 1) ^ c * (s + 1) ^ (d * c) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

namespace PolyBdd

theorem const (k : ℕ) : PolyBdd fun _ => k := ⟨k, fun s => by
  have : 1 ≤ (s + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  nlinarith⟩

theorem id : PolyBdd fun s => s := ⟨1, fun s => by simp⟩

theorem mono {t u : ℕ → ℕ} (hu : PolyBdd u) (h : ∀ s, t s ≤ u s) : PolyBdd t :=
  let ⟨c, hc⟩ := hu; ⟨c, fun s => (h s).trans (hc s)⟩

theorem add {t u : ℕ → ℕ} (ht : PolyBdd t) (hu : PolyBdd u) : PolyBdd fun s => t s + u s :=
  let ⟨c, hc⟩ := ht; let ⟨d, hd⟩ := hu
  ⟨c + d, fun s => (Nat.add_le_add (hc s) (hd s)).trans (poly_add c d s)⟩

theorem mul {t u : ℕ → ℕ} (ht : PolyBdd t) (hu : PolyBdd u) : PolyBdd fun s => t s * u s :=
  let ⟨c, hc⟩ := ht; let ⟨d, hd⟩ := hu
  ⟨_, fun s => (Nat.mul_le_mul (hc s) (hd s)).trans (poly_mul c d s)⟩

/-- Composition (no monotonicity of `t` is needed). -/
theorem comp {t u : ℕ → ℕ} (ht : PolyBdd t) (hu : PolyBdd u) : PolyBdd fun s => t (u s) := by
  obtain ⟨c, hc⟩ := ht; obtain ⟨d, hd⟩ := hu
  obtain ⟨C, hC⟩ := poly_comp c d
  exact ⟨C, fun s => (hc _).trans (hC s _ (hd s))⟩

/-- A polynomial bound is bounded by a monotone one. -/
theorem le_mono {t : ℕ → ℕ} (ht : PolyBdd t) :
    ∃ c, ∀ s s', s ≤ s' → t s ≤ c * (s' + 1) ^ c :=
  let ⟨c, hc⟩ := ht; ⟨c, fun s _ h => (hc s).trans (poly_mono le_rfl h)⟩

end PolyBdd

namespace PolyBound

variable {α β : Type*} [DEnc α] [DEnc β]

theorem of_polyBdd {t : ℕ → ℕ} (ht : PolyBdd t) {g : α → ℕ} (h : ∀ x, g x ≤ t (dsize x)) :
    PolyBound g := let ⟨c, hc⟩ := ht; ⟨c, fun x => (h x).trans (hc _)⟩

theorem const (k : ℕ) : PolyBound fun _ : α => k :=
  of_polyBdd (PolyBdd.const k) fun _ => le_rfl

theorem dsize : PolyBound (dsize : α → ℕ) := of_polyBdd PolyBdd.id fun _ => le_rfl

theorem mono {g h : α → ℕ} (hh : PolyBound h) (hgh : ∀ x, g x ≤ h x) : PolyBound g :=
  let ⟨c, hc⟩ := hh; ⟨c, fun x => (hgh x).trans (hc x)⟩

theorem add {g h : α → ℕ} (hg : PolyBound g) (hh : PolyBound h) : PolyBound fun x => g x + h x :=
  let ⟨c, hc⟩ := hg; let ⟨d, hd⟩ := hh
  ⟨c + d, fun x => (Nat.add_le_add (hc x) (hd x)).trans (poly_add c d _)⟩

theorem mul {g h : α → ℕ} (hg : PolyBound g) (hh : PolyBound h) : PolyBound fun x => g x * h x :=
  let ⟨c, hc⟩ := hg; let ⟨d, hd⟩ := hh
  ⟨_, fun x => (Nat.mul_le_mul (hc x) (hd x)).trans (poly_mul c d _)⟩

/-- Composition with a function of polynomially bounded output size. -/
theorem comp {g : β → ℕ} {f : α → β} (hg : PolyBound g)
    (hf : PolyBound fun x => Machine.dsize (f x)) :
    PolyBound fun x => g (f x) := by
  obtain ⟨c, hc⟩ := hg; obtain ⟨d, hd⟩ := hf
  obtain ⟨C, hC⟩ := poly_comp c d
  exact ⟨C, fun x => (hc _).trans (hC _ _ (hd x))⟩

/-- Post-composition with a polynomial. -/
theorem polyBdd_comp {t : ℕ → ℕ} (ht : PolyBdd t) {g : α → ℕ} (hg : PolyBound g) :
    PolyBound fun x => t (g x) := by
  obtain ⟨c, hc⟩ := ht; obtain ⟨d, hd⟩ := hg
  obtain ⟨C, hC⟩ := poly_comp c d
  exact ⟨C, fun x => (hc _).trans (hC _ _ (hd x))⟩

theorem pow {g : α → ℕ} (hg : PolyBound g) (k : ℕ) : PolyBound fun x => g x ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa [pow_succ] using ih.mul hg

end PolyBound

/-! ### Programs computing functions -/

section computes

variable {α β γ : Type*} [DEnc α] [DEnc β] [DEnc γ]

/-- `p` computes `f` within time `T`: from any store with `(toDat x).ser` in register `0` and
the other registers of `p` empty, it runs within `T x` steps to the store that differs only in
register `0`, which holds `(toDat (f x)).ser`. -/
def ProgComputes (p : Prog) (f : α → β) (T : α → ℕ) : Prop :=
  ∀ (x : α) (σ : Store), σ 0 = (toDat x).ser → (∀ r ∈ p.regs, r ≠ 0 → σ r = []) →
    Runs p σ (update σ 0 (toDat (f x)).ser) (T x)

theorem ProgComputes.mono {p : Prog} {f : α → β} {T T' : α → ℕ} (h : ProgComputes p f T)
    (hT : ∀ x, T x ≤ T' x) : ProgComputes p f T' :=
  fun x σ h0 hs => (h x σ h0 hs).mono (hT x)

theorem ProgComputes.congr {p : Prog} {f g : α → β} {T : α → ℕ} (h : ProgComputes p f T)
    (hfg : ∀ x, toDat (f x) = toDat (g x)) : ProgComputes p g T :=
  fun x σ h0 hs => by rw [← hfg]; exact h x σ h0 hs

/-- `PolyTime` in terms of `ProgComputes` and a `PolyBound` time bound. -/
theorem PolyTime.iff_computes {f : α → β} :
    PolyTime f ↔ ∃ p T, ProgComputes p f T ∧ PolyBound T := by
  constructor
  · rintro ⟨p, c, h⟩; exact ⟨p, _, h, c, fun _ => le_rfl⟩
  · rintro ⟨p, T, h, c, hc⟩; exact ⟨p, c, (h.mono hc)⟩

/-- Introduction rule for `PolyTime` with any polynomially bounded time. -/
theorem PolyTime.of_computes {p : Prog} {f : α → β} {T : α → ℕ} (h : ProgComputes p f T)
    (hT : PolyBound T) : PolyTime f := PolyTime.iff_computes.2 ⟨p, T, h, hT⟩

/-- Introduction rule for `PolyTime` with a time bound that is a polynomial in `dsize x`. -/
theorem PolyTime.of_polyBdd {p : Prog} {f : α → β} {t : ℕ → ℕ} (ht : PolyBdd t)
    (h : ProgComputes p f fun x => t (dsize x)) : PolyTime f :=
  PolyTime.of_computes h (PolyBound.of_polyBdd ht fun _ => le_rfl)

/-- Two functions with the same encoding of their outputs. -/
theorem PolyTime.congr {f g : α → β} (hf : PolyTime f) (h : ∀ x, toDat (f x) = toDat (g x)) :
    PolyTime g := by
  obtain ⟨p, T, hp, hT⟩ := PolyTime.iff_computes.1 hf
  exact PolyTime.of_computes (hp.congr h) hT

/-- `PolyTime` only depends on the encodings: the output may be replaced by its encoding. -/
theorem PolyTime.toDat_iff {f : α → β} : PolyTime (fun x => toDat (f x)) ↔ PolyTime f :=
  Iff.rfl

/-- `PolyTime` only depends on the encodings: a function factoring through `toDat`. -/
theorem PolyTime.of_toDat {g : Dat → β} (hg : PolyTime g) {f : α → β}
    (h : ∀ x, toDat (f x) = toDat (g (toDat x))) : PolyTime f := by
  obtain ⟨p, T, hp, ⟨c, hc⟩⟩ := PolyTime.iff_computes.1 hg
  refine PolyTime.of_computes (p := p) (T := fun x => T (toDat x)) (fun x σ h0 hs => ?_)
    ⟨c, fun x => hc _⟩
  rw [h]; exact hp _ σ h0 hs

/-! ### Growth of registers -/

theorem _root_.MIPStar.Machine.Prog.Exec.length_le {p : Prog} {σ σ' : Store} {t : ℕ}
    (h : Exec p σ σ' t) (r : ℕ) : (σ' r).length ≤ (σ r).length + t := by
  induction h with
  | skip => simp
  | push r' b σ =>
    rw [update_apply]; split_ifs with h
    · subst h; simp only [List.length_cons]; omega
    · omega
  | pop r' σ =>
    rw [update_apply]; split_ifs with h
    · subst h; simp only [List.length_tail]; omega
    · omega
  | seq _ _ ih₁ ih₂ => omega
  | caseNil _ _ ih => omega
  | caseF _ _ ih => omega
  | caseT _ _ ih => omega
  | loopDone _ => omega
  | loopStep _ _ _ ih₁ ih₂ => omega

theorem _root_.MIPStar.Machine.Prog.Runs.length_le {p : Prog} {σ σ' : Store} {n : ℕ}
    (h : Runs p σ σ' n) (r : ℕ) : (σ' r).length ≤ (σ r).length + n :=
  let ⟨_, ht, e⟩ := h; (e.length_le r).trans (by omega)

/-- The empty store with `l` in register `0`. -/
def inStore (l : List Bool) : Store := update (fun _ => []) 0 l

theorem inStore_scratch (l : List Bool) (p : Prog) : ∀ r ∈ p.regs, r ≠ 0 → inStore l r = [] :=
  fun r _ hr => by simp [inStore, hr]

theorem ProgComputes.dsize_le {p : Prog} {f : α → β} {T : α → ℕ} (h : ProgComputes p f T)
    (x : α) : dsize (f x) ≤ dsize x + T x := by
  have := (h x (inStore (toDat x).ser) (by simp [inStore]) (inStore_scratch _ p)).length_le 0
  simpa [inStore] using this

/-- **Output size is polynomially bounded.** -/
theorem PolyTime.size_le {f : α → β} (hf : PolyTime f) :
    ∃ c, ∀ x, dsize (f x) ≤ c * (dsize x + 1) ^ c := by
  obtain ⟨p, T, hp, hT⟩ := PolyTime.iff_computes.1 hf
  exact (PolyBound.dsize.add hT).mono fun x => hp.dsize_le x

/-- `PolyBound` form of `PolyTime.size_le`. -/
theorem PolyTime.sizeBound {f : α → β} (hf : PolyTime f) : PolyBound fun x => dsize (f x) :=
  hf.size_le

/-! ### Running a witness on renamed registers -/

/-- Run a witness on registers renamed by an injective `g`: the input sits in register `g 0`,
the scratch registers `g r` must be empty, and the registers outside the image of `g` are
untouched. -/
theorem ProgComputes.rename {p : Prog} {f : α → β} {T : α → ℕ} (h : ProgComputes p f T)
    {g : ℕ → ℕ} (hg : Injective g) (x : α) (τ : Store) (h0 : τ (g 0) = (toDat x).ser)
    (hs : ∀ r ∈ p.regs, r ≠ 0 → τ (g r) = []) :
    Runs (p.rename g) τ (update τ (g 0) (toDat (f x)).ser) (T x) := by
  have := (h x (τ ∘ g) h0 hs).rename hg
  rwa [← update_comp_eq_of_injective τ hg, extend_comp_update_of_inj hg] at this

/-- Run a witness shifted up by `k`: input in register `k`, scratch registers above `k`,
registers below `k` untouched. -/
theorem ProgComputes.shift {p : Prog} {f : α → β} {T : α → ℕ} (h : ProgComputes p f T)
    (k : ℕ) (x : α) (τ : Store) (h0 : τ k = (toDat x).ser)
    (hs : ∀ r ∈ p.regs, r ≠ 0 → τ (r + k) = []) :
    Runs (p.rename (· + k)) τ (update τ k (toDat (f x)).ser) (T x) := by
  have := h.rename (g := (· + k)) (add_left_injective k) x τ (by simpa using h0) hs
  simpa using this

/-- `PolyTime` form of the shift lemma. -/
theorem PolyTime.shift {f : α → β} (hf : PolyTime f) : ∃ (p : Prog) (c : ℕ), ∀ (k : ℕ) (x : α)
    (τ : Store), τ k = (toDat x).ser → (∀ r ∈ p.regs, r ≠ 0 → τ (r + k) = []) →
    Runs (p.rename (· + k)) τ (update τ k (toDat (f x)).ser) (c * (dsize x + 1) ^ c) :=
  let ⟨p, c, h⟩ := hf; ⟨p, c, fun k => ProgComputes.shift h k⟩

/-! ### Scratch registers in composite programs -/

/-- Scratch condition transferred to a store that agrees on registers `1, …, p.maxReg`. -/
theorem scratch_of_agree {p : Prog} {σ τ : Store} (hσ : ∀ r ∈ p.regs, r ≠ 0 → σ r = [])
    (h : ∀ r, r ≠ 0 → r ≤ p.maxReg → τ r = σ r) : ∀ r ∈ p.regs, r ≠ 0 → τ r = [] :=
  fun r hr h0 => by rw [h r h0 (mem_regs_le_maxReg p hr)]; exact hσ r hr h0

theorem scratch_mono {p q : Prog} (hpq : p.regs ⊆ q.regs) {σ : Store}
    (hσ : ∀ r ∈ q.regs, r ≠ 0 → σ r = []) : ∀ r ∈ p.regs, r ≠ 0 → σ r = [] :=
  fun r hr => hσ r (hpq hr)

end computes

end Machine

end MIPStar
