import LeanMipstar.Machine.Lib0
import LeanMipstar.Machine.Encode

/-!
# Unary arithmetic for timeout counters

Structured programs on unary numbers (`un k = replicate k true`): doubling, multiplication,
powering, and conversion of a binary constant or of the binary index register `0` to unary.
Every routine takes its scratch registers as parameters (empty on entry and on exit), and its
spec is functional with an explicit cost.
-/

namespace MIPStar

namespace Machine

namespace Timeout

open Prog Function

/-- Unary representation of `k` used by the timeout counters. -/
abbrev un (k : ℕ) : List Bool := List.replicate k true

theorem un_add (a b : ℕ) : un (a + b) = un a ++ un b := List.replicate_add ..

theorem un_succ (a : ℕ) : un (a + 1) = true :: un a := rfl

/-- One step of most-significant-bit-first binary reading. -/
def msb (a : ℕ) (b : Bool) : ℕ := 2 * a + b.toNat

theorem le_foldl_msb : ∀ (l : List Bool) (a : ℕ), a ≤ l.foldl msb a
  | [], _ => le_rfl
  | b :: l, a => by
    simp only [List.foldl_cons]
    exact le_trans (by unfold msb; omega) (le_foldl_msb l _)

/-- Reading the reversed bits of `c` most-significant first gives back `c`. -/
theorem foldl_msb_bits (c : ℕ) : (Nat.bits c).reverse.foldl msb 0 = c := by
  rw [List.foldl_reverse]
  have : ∀ l : List Bool, l.foldr (fun x y => msb y x) 0 = bitsVal l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.foldr_cons, ih, bitsVal, msb, Nat.bit_val]
  rw [this, bitsVal_bits]

/-! ### Doubling -/

/-- `d := 2 d` (unary); scratch `T`, `U`. -/
def dbl (d T U : ℕ) : Prog := copy d T U ;; moveRev T d

theorem runs_dbl {d T U : ℕ} (h1 : d ≠ T) (h2 : d ≠ U) (h3 : T ≠ U) (σ : Store) {a : ℕ}
    (hd : σ d = un a) (hT : σ T = []) (hU : σ U = []) :
    Runs (dbl d T U) σ (update σ d (un (2 * a))) (19 * a + 3) := by
  refine ((runs_copy (by simp [h1, h2, h3]) σ hU).seq (runs_moveRev h1.symm _)).of_eq ?_ ?_
  · have e : un (2 * a) = (un a).reverse ++ un a := by
      rw [List.reverse_replicate, ← un_add, two_mul]
    rw [e]; prog_ext
  · simp [hd, hT, h1]; omega

/-! ### Multiplication -/

/-- The loop of `mulBy`: for each unit of `T`, copy `f` in front of `x`. -/
def mulLoop (T x f U : ℕ) : Prog := loop T (pop T ;; copy f x U)

theorem runs_mulLoop {T x f U : ℕ} (h1 : T ≠ x) (h2 : T ≠ f) (h3 : T ≠ U) (h4 : x ≠ f)
    (h5 : x ≠ U) (h6 : f ≠ U) (b : ℕ) : ∀ (k : ℕ) (τ : Store), τ T = un k → τ f = un b →
    τ U = [] →
    Runs (mulLoop T x f U) τ (update (update τ T []) x (un (k * b) ++ τ x))
      (k * (13 * b + 5) + 1)
  | 0, τ, hT, _, _ => by
    refine (Runs.loopDone (by simpa using hT)).of_eq ?_ (by omega)
    simp only [List.replicate_zero] at hT
    simp only [zero_mul, List.replicate_zero, List.nil_append]
    prog_ext
  | k + 1, τ, hT, hf, hU => by
    have _ := h1.symm; have _ := h2.symm; have _ := h3.symm
    have _ := h4.symm; have _ := h5.symm; have _ := h6.symm
    have hb : Runs (pop T ;; copy f x U) τ
        (update (update τ T (un k)) x (un b ++ τ x)) (13 * b + 3) := by
      refine ((runs_pop T τ).seq (runs_copy (by simp [*]) _ ?_)).of_eq ?_ ?_
      · simp [*]
      · simp [*]
      · simp [*]; omega
    have ih := runs_mulLoop h1 h2 h3 h4 h5 h6 b k
      (update (update τ T (un k)) x (un b ++ τ x)) (by simp [*]) (by simp [*]) (by simp [*])
    refine (Runs.loopStep (by simp [hT]) hb ih).of_eq ?_ (by nlinarith)
    have e : un (k * b) ++ (un b ++ τ x) = un ((k + 1) * b) ++ τ x := by
      rw [Nat.succ_mul, un_add, List.append_assoc]
    simp only [update_self, update_of_ne h1.symm, e]
    prog_ext

/-- `x := x * f` (unary); scratch `T`, `U`. -/
def mulBy (x f T U : ℕ) : Prog := moveRev x T ;; mulLoop T x f U

theorem runs_mulBy {x f T U : ℕ} (h1 : T ≠ x) (h2 : T ≠ f) (h3 : T ≠ U) (h4 : x ≠ f)
    (h5 : x ≠ U) (h6 : f ≠ U) (σ : Store) {a b : ℕ} (hx : σ x = un a) (hf : σ f = un b)
    (hT : σ T = []) (hU : σ U = []) :
    Runs (mulBy x f T U) σ (update σ x (un (a * b))) (a * (13 * b + 11) + 2) := by
  refine ((runs_moveRev h1.symm σ).seq (runs_mulLoop h1 h2 h3 h4 h5 h6 b a _ ?_ ?_ ?_)).of_eq
    ?_ ?_
  · simp [hx, hT, List.reverse_replicate]
  · simp [*, Ne.symm h4, Ne.symm h2]
  · simp [*, Ne.symm h3, Ne.symm h5]
  · simp only [update_self, update_of_ne h1.symm, List.append_nil]
    prog_ext
  · simp [hx]; nlinarith

/-! ### Powering -/

/-- The powering loop: for each unit of `E`, `P := P * F`; scratch `T`, `U`. -/
def powLoop (E P F T U : ℕ) : Prog := loop E (pop E ;; mulBy P F T U)

/-- Distinctness of the five registers of `powLoop`. -/
structure Dist5 (E P F T U : ℕ) : Prop where
  eP : E ≠ P
  eF : E ≠ F
  eT : E ≠ T
  eU : E ≠ U
  pF : P ≠ F
  pT : P ≠ T
  pU : P ≠ U
  fT : F ≠ T
  fU : F ≠ U
  tU : T ≠ U

theorem runs_powLoop {E P F T U : ℕ} (h : Dist5 E P F T U) {b : ℕ} (hb1 : 1 ≤ b) :
    ∀ (k p : ℕ) (τ : Store), τ E = un k → τ P = un p → τ F = un b → τ T = [] → τ U = [] →
    Runs (powLoop E P F T U) τ (update (update τ E []) P (un (p * b ^ k)))
      (k * (p * b ^ k * (13 * b + 11) + 6) + 1)
  | 0, p, τ, hE, hP, _, _, _ => by
    refine (Runs.loopDone (by simpa using hE)).of_eq ?_ (by omega)
    simp only [List.replicate_zero] at hE
    simp only [pow_zero, mul_one, ← hP]
    prog_ext
  | k + 1, p, τ, hE, hP, hF, hT, hU => by
    obtain ⟨eP, eF, eT, eU, pF, pT, pU, fT, fU, tU⟩ := h
    have hb : Runs (pop E ;; mulBy P F T U) τ
        (update (update τ E (un k)) P (un (p * b))) (p * (13 * b + 11) + 3) := by
      refine ((runs_pop E τ).seq (runs_mulBy (a := p) (b := b) pT.symm fT.symm tU pF pU fU _
        ?_ ?_ ?_ ?_)).of_eq ?_ ?_
      · simp [eP.symm, hP]
      · simp [eF.symm, hF]
      · simp [eT.symm, hT]
      · simp [eU.symm, hU]
      · prog_ext
      · omega
    have ih := runs_powLoop ⟨eP, eF, eT, eU, pF, pT, pU, fT, fU, tU⟩ hb1 k (p * b)
      (update (update τ E (un k)) P (un (p * b)))
      (by simp [eP]) (by simp) (by simp [*, pF.symm, eF.symm])
      (by simp [*, pT.symm, eT.symm]) (by simp [*, pU.symm, eU.symm])
    have hle : p ≤ p * b ^ (k + 1) := Nat.le_mul_of_pos_right _ (pow_pos hb1 _)
    refine (Runs.loopStep (by simp [hE]) hb ih).of_eq ?_ ?_
    · have e : p * b * b ^ k = p * b ^ (k + 1) := by ring
      rw [e]; prog_ext
    · have e : p * b * b ^ k = p * b ^ (k + 1) := by ring
      rw [e]
      have := Nat.mul_le_mul_right (13 * b + 11) hle
      generalize p * b ^ (k + 1) * (13 * b + 11) = Y at *
      nlinarith

/-! ### Binary to unary -/

/-- The body of `bitsToU`: read one bit (most significant first) of `src` into `d`. -/
def bitsBody (src d T U : ℕ) : Prog :=
  case src skip (pop src ;; dbl d T U) (pop src ;; dbl d T U ;; push d true)

/-- `d := msb-fold of the bits of src` (unary), `src := []`; scratch `T`, `U`. -/
def bitsToU (src d T U : ℕ) : Prog := loop src (bitsBody src d T U)

theorem runs_bitsToU {src d T U : ℕ} (h1 : src ≠ d) (h2 : src ≠ T) (h3 : src ≠ U)
    (h4 : d ≠ T) (h5 : d ≠ U) (h6 : T ≠ U) :
    ∀ (l : List Bool) (a : ℕ) (τ : Store), τ src = l → τ d = un a → τ T = [] → τ U = [] →
    Runs (bitsToU src d T U) τ (update (update τ src []) d (un (l.foldl msb a)))
      (l.length * (19 * l.foldl msb a + 10) + 1)
  | [], a, τ, hs, hd, _, _ => by
    refine (Runs.loopDone hs).of_eq ?_ (by omega)
    simp only [List.foldl_nil, ← hd]
    prog_ext
  | b :: l, a, τ, hs, hd, hT, hU => by
    have _ := h1.symm; have _ := h2.symm; have _ := h3.symm
    have _ := h4.symm; have _ := h5.symm; have _ := h6.symm
    have hb : Runs (bitsBody src d T U) τ
        (update (update τ src l) d (un (msb a b))) (19 * a + 8) := by
      have hdbl := runs_dbl h4 h5 h6 (update τ src l) (a := a) (by simp [*]) (by simp [*])
        (by simp [*])
      have hpop : Runs (pop src) τ (update τ src l) 1 :=
        (runs_pop src τ).of_eq (by rw [hs]; rfl) le_rfl
      unfold bitsBody
      cases b
      · have h' := Runs.caseF (a := skip) (c := pop src ;; dbl d T U ;; push d true) hs
          (hpop.seq hdbl)
        refine h'.of_eq ?_ (by omega)
        simp only [msb, Bool.toNat_false, add_zero]
      · have h' := Runs.caseT (a := skip) (b := pop src ;; dbl d T U) hs
          (hpop.seq (hdbl.seq (runs_push d true _)))
        refine h'.of_eq ?_ (by omega)
        simp only [msb, Bool.toNat_true, update_self, un_succ]
        prog_ext
    have ih := runs_bitsToU h1 h2 h3 h4 h5 h6 l (msb a b)
      (update (update τ src l) d (un (msb a b))) (by simp [*]) (by simp [*]) (by simp [*])
      (by simp [*])
    have hF : a ≤ (b :: l).foldl msb a :=
      le_trans (by unfold msb; omega) (le_foldl_msb l (msb a b))
    refine (Runs.loopStep (by simp [hs]) hb ih).of_eq ?_ ?_
    · simp only [List.foldl_cons]
      prog_ext
    · simp only [List.foldl_cons, List.length_cons] at hF ⊢
      generalize l.foldl msb (msb a b) = F at *
      nlinarith

theorem size_le_self (c : ℕ) : Nat.size c ≤ c :=
  Nat.size_le.2 (Nat.lt_two_pow_self)

/-- `d := c` (unary) for a constant `c`, written in binary in the program; scratch `H`, `T`,
`U`. -/
def constU (d c H T U : ℕ) : Prog := pushConst H (Nat.bits c).reverse ;; bitsToU H d T U

theorem runs_constU {d H T U : ℕ} (h1 : H ≠ d) (h2 : H ≠ T) (h3 : H ≠ U)
    (h4 : d ≠ T) (h5 : d ≠ U) (h6 : T ≠ U) (c : ℕ) (σ : Store) (hd : σ d = [])
    (hH : σ H = []) (hT : σ T = []) (hU : σ U = []) :
    Runs (constU d c H T U) σ (update σ d (un c)) (20 * (c + 1) ^ 2) := by
  have _ := h1.symm; have _ := h2.symm; have _ := h3.symm
  have hl : (Nat.bits c).reverse.length ≤ c := by
    rw [List.length_reverse, Nat.size_eq_bits_len]; exact size_le_self c
  refine ((runs_pushConst H _ σ).seq (runs_bitsToU h1 h2 h3 h4 h5 h6
    (Nat.bits c).reverse 0 (update σ H ((Nat.bits c).reverse ++ σ H)) (by simp [hH])
    (by simp [*]) (by simp [*]) (by simp [*]))).of_eq ?_ ?_
  · rw [foldl_msb_bits]; prog_ext
  · rw [foldl_msb_bits]
    generalize (Nat.bits c).reverse.length = L at *
    nlinarith

/-- `d := n` (unary) where register `0` holds `Nat.bits n`; scratch `V`, `H`, `T`, `U`. -/
def nU (d V H T U : ℕ) : Prog := copy 0 V T ;; moveRev V H ;; bitsToU H d T U

theorem runs_nU {d V H T U : ℕ} (h0 : 0 < d) (h0V : 0 < V) (h0H : 0 < H) (h0T : 0 < T)
    (h0U : 0 < U) (hdV : d ≠ V) (hVH : V ≠ H) (hVT : V ≠ T) (hVU : V ≠ U)
    (h1 : H ≠ d) (h2 : H ≠ T) (h3 : H ≠ U) (h4 : d ≠ T) (h5 : d ≠ U) (h6 : T ≠ U)
    (n : ℕ) (σ : Store) (h0n : σ 0 = Nat.bits n) (hd : σ d = []) (hV : σ V = [])
    (hH : σ H = []) (hT : σ T = []) (hU : σ U = []) :
    Runs (nU d V H T U) σ (update σ d (un n)) (40 * (n + 1) ^ 2) := by
  have _ := h1.symm; have _ := h2.symm; have _ := h3.symm; have _ := h4.symm
  have _ := h5.symm; have _ := h6.symm; have _ := hdV.symm; have _ := hVH.symm
  have _ := hVT.symm; have _ := hVU.symm
  have _ : (0 : ℕ) ≠ d := by omega
  have _ : (0 : ℕ) ≠ V := by omega
  have _ : (0 : ℕ) ≠ H := by omega
  have _ : (0 : ℕ) ≠ T := by omega
  have _ : (0 : ℕ) ≠ U := by omega
  have hl : (Nat.bits n).length ≤ n := by
    rw [Nat.size_eq_bits_len]; exact size_le_self n
  refine ((runs_copy (r := 0) (by simp [*]) σ hT).seq ((runs_moveRev hVH _).seq
    (runs_bitsToU h1 h2 h3 h4 h5 h6 (Nat.bits n).reverse 0 _ (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])))).of_eq ?_ ?_
  · rw [foldl_msb_bits]; prog_ext
  · rw [foldl_msb_bits]
    simp only [update_self, update_of_ne', ne_eq, h0n, hV, List.append_nil, *,
      List.length_reverse, not_false_eq_true]
    generalize (Nat.bits n).length = L at *
    nlinarith

end Timeout

end Machine

end MIPStar
