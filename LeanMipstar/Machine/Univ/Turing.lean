import LeanMipstar.Machine.Univ.Search
import LeanMipstar.Machine.Univ.Back
import LeanMipstar.Machine.Encode
import Mathlib.Computability.PartrecCode

/-!
# The machine model is Turing complete

* `Prog.exists_of_partrec`: every partial recursive `f : ℕ →. ℕ` is computed by a structured
  program, with input and output in unary in register `0` (the other registers it mentions start
  empty; they are empty again at the end).
* `Univ.exists_universal_halting`: a single flat program `U` whose halting on the binary input
  `Nat.bits (encode c)` is exactly the halting of the code `c` on `0`
  (`Univ.HaltsIn`); `Univ.exists_universal_prog` is the structured version.

Both programs run a primitive recursive step-bounded interpreter (`Nat.Partrec.Code.evaln`)
inside an unbounded search (`Univ.search`); see `Univ/Prim.lean` and `Univ/Search.lean`.
-/

namespace MIPStar

namespace Machine

namespace Univ

open Prog Function Encodable Nat.Partrec

theorem Ex.caseF' {r : ℕ} {a b c : Prog} {σ σ' : Store} {l : List Bool}
    (hr : σ r = false :: l) (h : Ex b σ σ') : Ex (case r a b c) σ σ' :=
  let ⟨_, e⟩ := h; ⟨_, .caseF hr e⟩

/-! ### The search functions -/

/-- The search function for a code `c`: `encode (evaln k c x)`. -/
def evalnFn (c : Code) (v : List.Vector ℕ 2) : ℕ :=
  encode (Code.evaln v.head c v.tail.head)

theorem primrec'_evalnFn (c : Code) : Nat.Primrec' (evalnFn c) :=
  Nat.Primrec'.of_prim <| Primrec.encode.comp <| Code.primrec_evaln.comp <|
    (Primrec.pair (Primrec.pair Primrec.vector_head (Primrec.const c))
      (Primrec.vector_head.comp Primrec.vector_tail))

/-- The universal search function: `encode ((decode e).bind (evaln k · 0))`. -/
def univFn (v : List.Vector ℕ 2) : ℕ :=
  encode ((decode (α := Code) v.tail.head).bind fun c => Code.evaln v.head c 0)

theorem primrec'_univFn : Nat.Primrec' univFn := by
  refine Nat.Primrec'.of_prim <| Primrec.encode.comp <|
    Primrec.option_bind (Primrec.decode.comp (Primrec.vector_head.comp Primrec.vector_tail)) ?_
  exact Code.primrec_evaln.comp <| Primrec.pair (Primrec.pair
    (Primrec.vector_head.comp Primrec.fst) Primrec.snd) (Primrec.const 0)

theorem encode_option_ne_zero {o : Option ℕ} : encode o ≠ 0 ↔ ∃ y, o = some y := by
  cases o <;> simp [encode_none, encode_some]

theorem encode_option_sub_one {o : Option ℕ} {y : ℕ} (h : o = some y) : encode o - 1 = y := by
  subst h; simp [encode_some, encode_nat]

/-! ### Binary to unary conversion -/

/-- One step of reading a big-endian bit string: double the accumulator, add the bit. -/
def msbStep (a : ℕ) (b : Bool) : ℕ := 2 * a + b.toNat

theorem foldl_msbStep_reverse (L : List Bool) : L.reverse.foldl msbStep 0 = bitsVal L := by
  rw [List.foldl_reverse]
  induction L with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, ih, bitsVal, msbStep, Nat.bit_val]

/-- Loop body of the conversion: register `1` holds the remaining bits (most significant
first), register `2` the accumulator in unary; `3`, `4` are scratch. -/
def convBody : Prog :=
  copy 2 3 4 ;; move 3 2 4 ;; case 1 skip (pop 1) (pop 1 ;; push 2 true)

/-- Binary (register `0`, `Nat.bits` order) to unary (register `2`). -/
def binToUnary : Prog := moveRev 0 1 ;; loop 1 convBody

theorem binToUnary_spec (σ : Store) (h1 : σ 1 = []) (h2 : σ 2 = []) (h3 : σ 3 = [])
    (h4 : σ 4 = []) : ∃ σ', Ex binToUnary σ σ' ∧ σ' 2 = unary (bitsVal (σ 0)) ∧
      σ' 0 = [] ∧ σ' 1 = [] ∧ σ' 3 = [] ∧ σ' 4 = [] ∧ ∀ r, 5 ≤ r → σ' r = σ r := by
  set L := σ 0
  let I : Store → Prop := fun τ => ∃ a, τ 2 = unary a ∧ (τ 1).foldl msbStep a = bitsVal L ∧
    τ 0 = [] ∧ τ 3 = [] ∧ τ 4 = [] ∧ ∀ r, 5 ≤ r → τ r = σ r
  have hstep : ∀ τ, I τ → τ 1 ≠ [] → ∃ τ', Ex convBody τ τ' ∧ I τ' ∧
      (τ' 1).length < (τ 1).length := by
    rintro τ ⟨a, ha, hf, t0, t3, t4, hout⟩ hne
    obtain ⟨bb, l, hl⟩ := List.exists_cons_of_ne_nil hne
    have ea := ex_copy_unary (r := 2) (o := 3) (t := 4)
      (nodup3 (by omega) (by omega) (by omega)) τ t4 t3
    set τa := update τ 3 (τ 2) with hτa
    have ta4 : τa 4 = [] := by rw [hτa, update_of_ne (by omega), t4]
    have eb := ex_of_runs (runs_move (r := 3) (s := 2) (t := 4)
      (nodup3 (by omega) (by omega) (by omega)) τa ta4)
    set τb := update (update τa 3 []) 2 (τa 3 ++ τa 2) with hτb
    have tb2 : τb 2 = unary (2 * a) := by
      rw [hτb, update_self, hτa, update_self, update_of_ne (by omega), ha, unary, unary,
        List.replicate_append_replicate, two_mul]
    have tb1 : τb 1 = bb :: l := by
      rw [hτb, update_of_ne (by omega), update_of_ne (by omega), hτa, update_of_ne (by omega), hl]
    have tbo : ∀ r, r ≠ 2 → r ≠ 3 → τb r = τ r := fun r h2 h3 => by
      rw [hτb, update_of_ne h2, update_of_ne h3, hτa, update_of_ne h3]
    have tb3 : τb 3 = [] := by
      rw [hτb, update_of_ne (by omega), update_self]
    cases bb with
    | false =>
      refine ⟨_, ea.seq (eb.seq (Ex.caseF' tb1 (Ex.pop' 1 τb))),
        ⟨2 * a, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩, ?_⟩
      · rw [update_of_ne (by omega), tb2]
      · rw [update_self, tb1, List.tail_cons, ← hf, hl, List.foldl_cons]
        simp [msbStep]
      · rw [update_of_ne (by omega), tbo 0 (by omega) (by omega), t0]
      · rw [update_of_ne (by omega), tb3]
      · rw [update_of_ne (by omega), tbo 4 (by omega) (by omega), t4]
      · rw [update_of_ne (by omega), tbo r (by omega) (by omega), hout r hr]
      · rw [update_self, tb1, hl]; simp
    | true =>
      have ep := Ex.pop' 1 τb
      refine ⟨_, ea.seq (eb.seq (Ex.caseT' tb1 (ep.seq (Ex.push' 2 true _)))),
        ⟨2 * a + 1, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩, ?_⟩
      · rw [update_self, update_of_ne (by omega), tb2, unary_succ]
      · rw [update_of_ne (by omega), update_self, tb1, List.tail_cons, ← hf, hl,
          List.foldl_cons]
        simp [msbStep]
      · rw [update_of_ne (by omega), update_of_ne (by omega), tbo 0 (by omega) (by omega), t0]
      · rw [update_of_ne (by omega), update_of_ne (by omega), tb3]
      · rw [update_of_ne (by omega), update_of_ne (by omega), tbo 4 (by omega) (by omega), t4]
      · rw [update_of_ne (by omega), update_of_ne (by omega), tbo r (by omega) (by omega),
          hout r hr]
      · rw [update_of_ne (by omega), update_self, tb1, hl]; simp
  have e0 := ex_of_runs (runs_moveRev (show (0 : ℕ) ≠ 1 by omega) σ)
  have hI0 : I (update (update σ 0 []) 1 ((σ 0).reverse ++ σ 1)) := by
    refine ⟨0, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · rw [update_of_ne (by omega), update_of_ne (by omega), h2]; rfl
    · rw [update_self, h1, List.append_nil]; exact foldl_msbStep_reverse L
    · rw [update_of_ne (by omega), update_self]
    · rw [update_of_ne (by omega), update_of_ne (by omega), h3]
    · rw [update_of_ne (by omega), update_of_ne (by omega), h4]
    · rw [update_of_ne (by omega), update_of_ne (by omega)]
  obtain ⟨σ', e, ⟨a, ha, hf, t0, t3, t4, hout⟩, hfin⟩ :=
    Ex.loop I (fun τ => (τ 1).length) hstep _ hI0
  rw [hfin, List.foldl_nil] at hf
  exact ⟨σ', e0.seq e, by rw [ha, hf], t0, hfin, t3, t4, hout⟩

/-! ### Target 2: a universal machine -/

/-- Width of the work area of the primitive recursive part of the universal search. -/
noncomputable def univW : ℕ := Classical.choose (Computes.of_primrec' primrec'_univFn)

/-- The program family computing `univFn`. -/
noncomputable def univP : (Fin 2 → ℕ) → ℕ → ℕ → Prog :=
  Classical.choose (Classical.choose_spec (Computes.of_primrec' primrec'_univFn))

theorem univP_computes : Computes univFn univW univP :=
  Classical.choose_spec (Classical.choose_spec (Computes.of_primrec' primrec'_univFn))

/-- The structured universal program: convert the binary input to unary (register `2`), then
search for a step bound `k` at which `evaln k c 0` succeeds, writing the result to register `0`. -/
noncomputable def univProg : Prog := binToUnary ;; search univP univW 2 0 5

/-- The flat universal machine. -/
noncomputable def univFlat : Flat := compile univProg

/-- `U` halts within `n` steps on the binary encoding of the code `c`. -/
def HaltsIn (U : Flat) (n : ℕ) (c : Code) : Prop :=
  HaltsWithin U (init [Nat.bits (encode c)]) n

theorem univProg_terminates_iff (c : Code) :
    (∃ σ', Ex univProg (init [Nat.bits (encode c)]).st σ') ↔ (c.eval 0).Dom := by
  set σ := (init [Nat.bits (encode c)]).st with hσdef
  have hσ : ∀ r, 1 ≤ r → σ r = [] := by
    intro r hr; rcases r with _ | r
    · omega
    · rfl
  obtain ⟨σ1, e1, h12, h10, -, h13, h14, h1o⟩ :=
    binToUnary_spec σ (hσ 1 le_rfl) (hσ 2 (by omega)) (hσ 3 (by omega)) (hσ 4 (by omega))
  have h12' : σ1 2 = unary (encode c) := by rw [h12]; exact congrArg unary (bitsVal_bits _)
  have hw : ∀ r, 5 ≤ r → r < 5 + 4 + univW → σ1 r = [] := fun r h _ => by
    rw [h1o r h]; exact hσ r (by omega)
  have happ : ∀ k, app2 univFn k (encode c) = encode (Code.evaln k c 0) := by
    intro k; simp [app2, univFn]
  constructor
  · rintro ⟨σ', e⟩
    obtain ⟨σ1', e1', e2⟩ := e.of_seq
    rw [e1'.det e1] at e2
    obtain ⟨k, hk⟩ := search_dom univP_computes (by omega) (by omega) (by omega) h12' h10 hw e2
    rw [happ, encode_option_ne_zero] at hk
    obtain ⟨y, hy⟩ := hk
    exact Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound hy⟩
  · intro hd
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hy
    have hex : ∃ k, app2 univFn k (encode c) ≠ 0 :=
      ⟨k, by rw [happ, encode_option_ne_zero]; exact ⟨y, hk⟩⟩
    obtain ⟨σ', e, -⟩ := search_spec univP_computes (by omega) (by omega) (by omega) h12' h10 hw hex
    exact ⟨σ', e1.seq e⟩

/-- **Universal program (structured version).** -/
theorem exists_universal_prog : ∃ p : Prog, ∀ c : Code,
    (c.eval 0).Dom ↔ ∃ σ' t, Exec p (init [Nat.bits (encode c)]).st σ' t := by
  refine ⟨univProg, fun c => ?_⟩
  rw [← univProg_terminates_iff]
  exact ⟨fun ⟨σ', t, e⟩ => ⟨σ', t, e⟩, fun ⟨σ', t, e⟩ => ⟨σ', t, e⟩⟩

/-- **A universal machine.** A single flat program `U` whose halting time is monotone and which
halts on the binary encoding of a code `c` exactly when `c` halts on input `0`. -/
theorem exists_universal_halting :
    ∃ U : Flat, (∀ c n n', n ≤ n' → HaltsIn U n c → HaltsIn U n' c) ∧
      ∀ c : Code, (c.eval 0).Dom ↔ ∃ n, HaltsIn U n c := by
  refine ⟨univFlat, fun c n n' hn h => HaltsWithin.mono h hn, fun c => ?_⟩
  rw [← univProg_terminates_iff]
  have := exists_exec_iff_halts univProg (init [Nat.bits (encode c)]).st
  exact ⟨fun ⟨σ', t, e⟩ => this.mp ⟨σ', t, e⟩,
    fun h => let ⟨σ', t, e⟩ := this.mpr h; ⟨σ', t, e⟩⟩

end Univ

/-! ### Target 1 -/

open Univ Function Encodable Nat.Partrec in
/-- **Turing completeness.** Every partial recursive function is computed by a structured
program, with input and output in unary in register `0`, provided the other registers the
program mentions start empty (they are empty again at the end). If the program terminates, the
function is defined. -/
theorem Prog.exists_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ p : Prog, ∀ (x : ℕ) (σ : Store), σ 0 = unary x → (∀ r ∈ p.regs, r ≠ 0 → σ r = []) →
      (∀ y ∈ f x, ∃ t, Exec p σ (update σ 0 (unary y)) t) ∧
      ((∃ σ' t, Exec p σ σ' t) → (f x).Dom) := by
  obtain ⟨c, rfl⟩ := Code.exists_code.mp hf
  obtain ⟨w, P, hP⟩ := Computes.of_primrec' (primrec'_evalnFn c)
  refine ⟨moveRev 0 1 ;; search P w 1 0 2 ;; clearRange 1 (5 + w), fun x σ hx hr => ?_⟩
  have hcl : ∀ r, 1 ≤ r → r < 1 + (5 + w) → σ r = [] := fun r h1 h2 =>
    hr r (by simp only [regs, Finset.mem_union, mem_regs_clearRange]; omega) (by omega)
  have e0 := ex_of_runs (runs_moveRev (show (0 : ℕ) ≠ 1 by omega) σ)
  set σ1 := update (update σ 0 []) 1 ((σ 0).reverse ++ σ 1) with hσ1
  have h11 : σ1 1 = unary x := by
    rw [hσ1, update_self, hx, reverse_unary, hcl 1 le_rfl (by omega), List.append_nil]
  have h10 : σ1 0 = [] := by rw [hσ1, update_of_ne (by omega), update_self]
  have hw : ∀ r, 2 ≤ r → r < 2 + 4 + w → σ1 r = [] := fun r h1 h2 => by
    rw [hσ1, update_of_ne (by omega), update_of_ne (by omega)]; exact hcl r (by omega) (by omega)
  have happ : ∀ k, app2 (evalnFn c) k x = encode (Code.evaln k c x) := fun k => rfl
  constructor
  · intro y hy
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hy
    have hex : ∃ k, app2 (evalnFn c) k x ≠ 0 :=
      ⟨k, by rw [happ, encode_option_ne_zero]; exact ⟨y, hk⟩⟩
    obtain ⟨σ2, e, hO, hout⟩ := search_spec hP (by omega) (by omega) (by omega) h11 h10 hw hex
    have hfind := Nat.find_spec hex
    rw [happ, encode_option_ne_zero] at hfind
    obtain ⟨y', hy'⟩ := hfind
    rw [happ, encode_option_sub_one hy'] at hO
    have hyy : y' = y := Part.mem_unique (Code.evaln_sound hy') hy
    subst hyy
    have e2 := ex_clearRange 1 (5 + w) σ2
    have hfin : wipe 1 (5 + w) σ2 = update σ 0 (unary y') := by
      funext r
      simp only [wipe]
      by_cases h1 : 1 ≤ r ∧ r < 1 + (5 + w)
      · rw [if_pos h1, update_of_ne (by omega), hcl r h1.1 h1.2]
      · rw [if_neg h1]
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · rw [hO, update_self]
        · rw [hout r (by omega) (by omega), hσ1, update_of_ne (by omega), update_of_ne (by omega),
            update_of_ne (by omega)]
    rw [hfin] at e2
    obtain ⟨t, et⟩ := e0.seq (e.seq e2)
    exact ⟨t, et⟩
  · rintro ⟨σ', t, e⟩
    obtain ⟨σa, ea, eb⟩ := Ex.of_seq ⟨t, e⟩
    rw [ea.det e0] at eb
    obtain ⟨σb, eb, -⟩ := eb.of_seq
    obtain ⟨k, hk⟩ := search_dom hP (by omega) (by omega) (by omega) h11 h10 hw eb
    rw [happ, encode_option_ne_zero] at hk
    obtain ⟨y, hy⟩ := hk
    exact Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound hy⟩

end Machine

end MIPStar
