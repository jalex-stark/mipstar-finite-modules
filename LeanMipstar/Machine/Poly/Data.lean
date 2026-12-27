import LeanMipstar.Machine.Poly.Closure

/-!
# Constructors and eliminators for `Unit`, `Option`, `Sum`, `List`

* `Unit`: `PolyTime.unit`.
* `Option`: `PolyTime.some`, `PolyTime.none`, `PolyTime.optionCasesOn`, `PolyTime.optionElim`,
  `PolyTime.optionGetD`, `PolyTime.optionIsSome`, `PolyTime.optionMap`, `PolyTime.optionBind`.
* `Sum`: `PolyTime.inl`, `PolyTime.inr`, `PolyTime.sumCasesOn` (with its own program
  `sumProg`), `PolyTime.sumElim`.
* `List`: `PolyTime.listNil`, `PolyTime.listCons`, `PolyTime.listCasesOn`, `PolyTime.listHead?`,
  `PolyTime.listHeadD`, `PolyTime.listTail`, `PolyTime.listIsEmpty`.
-/

namespace MIPStar

namespace Machine

open Function Prog

section data

variable {α β γ δ : Type*} [DEnc α] [DEnc β] [DEnc γ] [DEnc δ]

/-! ### Unit -/

/-- The unit value. -/
theorem PolyTime.unit : PolyTime fun _ : α => () := PolyTime.const ()

/-! ### Option -/

/-- `some`. -/
theorem PolyTime.some {f : α → β} (hf : PolyTime f) : PolyTime fun x => some (f x) :=
  (hf.pair (PolyTime.const ())).congr fun _ => rfl

/-- `none`. -/
theorem PolyTime.none : PolyTime fun _ : α => (none : Option β) := PolyTime.const _

/-- **Case analysis on an option.** -/
theorem PolyTime.optionCasesOn {o : α → Option β} {g : α → γ} {h : α × β → γ}
    (ho : PolyTime o) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun x => match o x with
      | Option.none => g x
      | Option.some b => h (x, b) := by
  refine PolyTime.casesOn (ε₂ := Unit) (h := fun y : α × (β × Unit) => h (y.1, y.2.1)) ho hg
    (hh.comp (PolyTime.fst.pair (PolyTime.fst.comp PolyTime.snd))) fun x => ?_
  cases hox : o x with
  | none => exact Or.inl ⟨by simp, rfl⟩
  | some b => exact Or.inr ⟨b, (), by simp, rfl⟩

/-- `Option.elim` with polynomial-time branches. -/
theorem PolyTime.optionElim {o : α → Option β} {g : α → γ} {h : α × β → γ}
    (ho : PolyTime o) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun x => (o x).elim (g x) fun b => h (x, b) :=
  (PolyTime.optionCasesOn ho hg hh).congr fun x => by cases o x <;> rfl

/-- `Option.getD`. -/
theorem PolyTime.optionGetD {o : α → Option β} {d : α → β} (ho : PolyTime o)
    (hd : PolyTime d) : PolyTime fun x => (o x).getD (d x) :=
  (PolyTime.optionCasesOn ho hd PolyTime.snd).congr fun x => by cases o x <;> rfl

/-- `Option.isSome`. -/
theorem PolyTime.optionIsSome {o : α → Option β} (ho : PolyTime o) :
    PolyTime fun x => (o x).isSome :=
  (PolyTime.optionCasesOn ho (PolyTime.const false) (PolyTime.const true)).congr fun x => by
    cases o x <;> rfl

/-- `Option.map`. -/
theorem PolyTime.optionMap {o : α → Option β} {f : α × β → γ} (ho : PolyTime o)
    (hf : PolyTime f) : PolyTime fun x => (o x).map fun b => f (x, b) :=
  (PolyTime.optionCasesOn ho PolyTime.none (PolyTime.some hf)).congr fun x => by
    cases o x <;> rfl

/-- `Option.bind`. -/
theorem PolyTime.optionBind {o : α → Option β} {f : α × β → Option γ} (ho : PolyTime o)
    (hf : PolyTime f) : PolyTime fun x => (o x).bind fun b => f (x, b) :=
  (PolyTime.optionCasesOn ho PolyTime.none hf).congr fun x => by cases o x <;> rfl

/-! ### List: constructors and case analysis -/

/-- `[]`. -/
theorem PolyTime.listNil : PolyTime fun _ : α => ([] : List β) := PolyTime.const _

/-- `List.cons`. -/
theorem PolyTime.listCons {f : α → β} {l : α → List β} (hf : PolyTime f) (hl : PolyTime l) :
    PolyTime fun x => f x :: l x :=
  (hf.pair hl).congr fun _ => rfl

/-- **Case analysis on a list.** -/
theorem PolyTime.listCasesOn {l : α → List β} {g : α → γ} {h : α × (β × List β) → γ}
    (hl : PolyTime l) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun x => match l x with
      | [] => g x
      | b :: t => h (x, (b, t)) := by
  refine PolyTime.casesOn hl hg hh fun x => ?_
  cases hlx : l x with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons b t => exact Or.inr ⟨b, t, by simp, rfl⟩

/-- `List.head?`. -/
theorem PolyTime.listHead? {l : α → List β} (hl : PolyTime l) :
    PolyTime fun x => (l x).head? :=
  (PolyTime.listCasesOn hl PolyTime.none
    (PolyTime.some (PolyTime.fst.comp PolyTime.snd))).congr fun x => by cases l x <;> rfl

/-- `List.headD`. -/
theorem PolyTime.listHeadD {l : α → List β} {d : α → β} (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => (l x).headD (d x) :=
  (PolyTime.listCasesOn hl hd (PolyTime.fst.comp PolyTime.snd)).congr fun x => by
    cases l x <;> rfl

/-- `List.tail`. -/
theorem PolyTime.listTail {l : α → List β} (hl : PolyTime l) :
    PolyTime fun x => (l x).tail :=
  (PolyTime.listCasesOn hl PolyTime.listNil
    (PolyTime.snd.comp PolyTime.snd)).congr fun x => by cases l x <;> rfl

/-- `List.isEmpty`. -/
theorem PolyTime.listIsEmpty {l : α → List β} (hl : PolyTime l) :
    PolyTime fun x => (l x).isEmpty :=
  (PolyTime.listCasesOn hl (PolyTime.const true) (PolyTime.const false)).congr fun x => by
    cases l x <;> rfl

/-! ### Sum -/

/-- `Sum.inl`. -/
theorem PolyTime.inl {f : α → β} (hf : PolyTime f) :
    PolyTime fun x => (Sum.inl (f x) : β ⊕ γ) :=
  ((PolyTime.const ()).pair hf).congr fun _ => rfl

/-- `Sum.inr`. -/
theorem PolyTime.inr {f : α → γ} (hf : PolyTime f) :
    PolyTime fun x => (Sum.inr (f x) : β ⊕ γ) :=
  ((PolyTime.const true).pair hf).congr fun _ => rfl

/-- Program for case analysis on a sum: after computing `s x` in register `6`, strip the tag
and run `pg` on `(x, b)` (for `inl b`) or `ph` on `(x, c)` (for `inr c`). -/
def sumProg (ps pg ph : Prog) : Prog :=
  (copy 0 6 1 ;; ps.rename (· + 6)) ;; pop 6 ;;
    case 6 skip (pop 6 ;; attachProg ;; pg) (pop 6 ;; pop 6 ;; pop 6 ;; attachProg ;; ph)

/-- The common prefix of `casesProg`/`sumProg`: copy the input to register `6` and run a
witness shifted there. -/
theorem ProgComputes.runs_copyShift {p : Prog} {f : α → β} {T : α → ℕ} (hf : ProgComputes p f T)
    (x : α) (σ : Store) (h0 : σ 0 = (toDat x).ser) (h1 : σ 1 = []) (h6 : σ 6 = [])
    (hs : ∀ r, 6 < r → r - 6 ∈ p.regs → σ r = []) :
    Runs (copy 0 6 1 ;; p.rename (· + 6)) σ (update σ 6 (toDat (f x)).ser)
      (13 * dsize x + 2 + T x) := by
  have e1 : Runs (copy 0 6 1) σ (update σ 6 (toDat x).ser) (13 * dsize x + 2) :=
    (runs_copy (r := 0) (s := 6) (t := 1) (by decide) σ h1).of_eq (by rw [h0, h6, List.append_nil])
      (by rw [h0, length_ser_toDat])
  have e2 := hf.shift 6 x (update σ 6 (toDat x).ser) (by rw [update_self]) fun r hr hr0 => by
    rw [update_of_ne (by omega)]; exact hs _ (by omega) (by simpa using hr)
  exact e1.seq (e2.of_eq (by rw [update_idem]) le_rfl)

theorem ProgComputes.sumCasesOn {ps pg ph : Prog} {s : α → β ⊕ γ} {g : α × β → δ}
    {h : α × γ → δ} {Ts T' : α → ℕ} {Tg : α × β → ℕ} {Th : α × γ → ℕ}
    (hs : ProgComputes ps s Ts) (hg : ProgComputes pg g Tg) (hh : ProgComputes ph h Th)
    (hTg : ∀ x b, s x = .inl b → Tg (x, b) ≤ T' x)
    (hTh : ∀ x c, s x = .inr c → Th (x, c) ≤ T' x) :
    ProgComputes (sumProg ps pg ph)
      (fun x => Sum.elim (fun b => g (x, b)) (fun c => h (x, c)) (s x))
      fun x => Ts x + T' x + 40 * (dsize x + dsize (s x)) + 30 := by
  intro x σ h0 hσ
  have h1 : σ 1 = [] := hσ 1 (by simp [sumProg, copy, moveRev, forBits, regs]) one_ne_zero
  have h6 : σ 6 = [] := hσ 6 (by simp [sumProg, copy, unload, moveRev, forBits, regs])
    (by decide)
  have e12 := hs.runs_copyShift x σ h0 h1 h6 fun r hr hm => hσ r
    (by
      have := mem_regs_rename (· + 6) hm
      simp only [show r - 6 + 6 = r by omega] at this
      simp [sumProg, regs, this]) (by omega)
  rcases hsx : s x with b | c
  · rw [hsx] at e12
    simp only [toDat_inl, Dat.ser_cons, Dat.ser_nil, List.cons_append, List.nil_append] at e12
    have ep : Runs (pop 6) (update σ 6 (true :: false :: (toDat b).ser))
        (update σ 6 (false :: (toDat b).ser)) 1 :=
      (runs_pop 6 _).of_eq (by simp) le_rfl
    have ep' : Runs (pop 6) (update σ 6 (false :: (toDat b).ser))
        (update σ 6 (toDat b).ser) 1 :=
      (runs_pop 6 _).of_eq (by simp) le_rfl
    have ea : Runs attachProg (update σ 6 (toDat b).ser) (update σ 0 (toDat (x, b)).ser)
        (24 * (dsize x + dsize b) + 17) := by
      refine (runs_attachProg _ (by simp [h1])).of_eq ?_ (by simp [h0, dsize])
      funext z; simp only [update_apply]
      split_ifs <;> simp_all
    have eg := hg (x, b) (update σ 0 (toDat (x, b)).ser) (by rw [update_self]) (scratch_sub
      (fun r hr => by simp [sumProg, regs, hr]) hσ fun r hr => by simp [hr])
    have := hTg x b hsx
    refine (e12.seq (ep.seq (Runs.caseF (l := (toDat b).ser) ?_
      (ep'.seq (ea.seq eg))))).of_eq ?_ ?_
    · simp
    · simp [hsx]
    · simp only [hsx, dsize_inl]; omega
  · rw [hsx] at e12
    simp only [toDat_inr, Dat.ser_cons, Dat.ser_nil, List.cons_append, List.nil_append] at e12
    have ep : ∀ (l : List Bool) (bit : Bool), Runs (pop 6) (update σ 6 (bit :: l))
        (update σ 6 l) 1 := fun l bit => (runs_pop 6 _).of_eq (by simp) le_rfl
    have ea : Runs attachProg (update σ 6 (toDat c).ser) (update σ 0 (toDat (x, c)).ser)
        (24 * (dsize x + dsize c) + 17) := by
      refine (runs_attachProg _ (by simp [h1])).of_eq ?_ (by simp [h0, dsize])
      funext z; simp only [update_apply]
      split_ifs <;> simp_all
    have eh := hh (x, c) (update σ 0 (toDat (x, c)).ser) (by rw [update_self]) (scratch_sub
      (fun r hr => by simp [sumProg, regs, hr]) hσ fun r hr => by simp [hr])
    have := hTh x c hsx
    refine (e12.seq ((ep _ _).seq (Runs.caseT (l := false :: false :: (toDat c).ser) ?_
      ((ep _ _).seq ((ep _ _).seq ((ep _ _).seq (ea.seq eh))))))).of_eq ?_ ?_
    · simp
    · simp [hsx]
    · simp only [hsx, dsize_inr]; omega

/-- **Case analysis on a sum.** -/
theorem PolyTime.sumCasesOn {s : α → β ⊕ γ} {g : α × β → δ} {h : α × γ → δ}
    (hs : PolyTime s) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun x => Sum.elim (fun b => g (x, b)) (fun c => h (x, c)) (s x) := by
  obtain ⟨ps, Ts, hps, hTs⟩ := PolyTime.iff_computes.1 hs
  obtain ⟨pg, cg, hpg⟩ := hg
  obtain ⟨ph, ch, hph⟩ := hh
  refine PolyTime.of_computes (hps.sumCasesOn hpg hph (Tg := fun y => cg * (dsize y + 1) ^ cg)
    (Th := fun y => ch * (dsize y + 1) ^ ch)
    (T' := fun x => cg * (dsize x + dsize (s x) + 1) ^ cg + ch * (dsize x + dsize (s x) + 1) ^ ch)
    ?_ ?_) ?_
  · intro x b hb
    have : dsize (x, b) + 1 ≤ dsize x + dsize (s x) + 1 := by simp [hb]
    exact le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _))
  · intro x c hc
    have : dsize (x, c) + 1 ≤ dsize x + dsize (s x) + 1 := by simp [hc]
    exact le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _))
  · have hb := (PolyBound.dsize.add hs.sizeBound)
    exact ((hTs.add ((PolyBound.polyBdd_comp ⟨cg, fun s => le_rfl⟩ hb).add
      (PolyBound.polyBdd_comp ⟨ch, fun s => le_rfl⟩ hb))).add
      ((PolyBound.const 40).mul hb)).add (PolyBound.const 30)

/-- `Sum.elim` with polynomial-time branches (match form). -/
theorem PolyTime.sumMatch {s : α → β ⊕ γ} {g : α × β → δ} {h : α × γ → δ}
    (hs : PolyTime s) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun x => match s x with
      | .inl b => g (x, b)
      | .inr c => h (x, c) :=
  (PolyTime.sumCasesOn hs hg hh).congr fun x => by cases s x <;> rfl

end data

end Machine

end MIPStar
