import LeanMipstar.Machine.Poly.Basic

/-!
# Tree primitives as programs

* `treeMove r s cnt u`: parse one serialized tree off the top of register `r` and put it in
  front of register `s` (a loop with a unary pending-subtree counter in `cnt`), `runs_treeMove`.
* `treeDrop`: parse one tree off `r` and discard it.
* Fixed-register programs for the projections of a pair (`fstProg`, `sndProg`) and the equality
  test of two trees (`eqProg`), with their specs `runs_fstProg`, `runs_sndProg`, `runs_eqProg`.
-/

namespace MIPStar

namespace Machine

namespace Prog

open Function

/-- One step of the tree parser: move the top bit of `r` onto `u` and update the counter. -/
def treeBody (r u cnt : ℕ) : Prog :=
  case r skip (pop r ;; push u false ;; pop cnt) (pop r ;; push u true ;; push cnt true)

/-- Move one serialized tree from the top of `r` in front of `s`; scratch `cnt`, `u`. -/
def treeMove (r s cnt u : ℕ) : Prog :=
  push cnt true ;; loop cnt (treeBody r u cnt) ;; moveRev u s

/-- The parsing loop on a forest: the counter holds one token per pending tree. -/
theorem runs_treeLoop {r u cnt : ℕ} (hd : [r, u, cnt].Nodup) (rest : List Bool) :
    ∀ (ds : List Dat) (σ : Store), σ r = (ds.map Dat.ser).flatten ++ rest →
    σ cnt = List.replicate ds.length true →
    Runs (loop cnt (treeBody r u cnt)) σ
      (update (update (update σ r rest) cnt []) u ((ds.map Dat.ser).flatten.reverse ++ σ u))
      (7 * (ds.map Dat.size).sum + 1) := by
  have hd' := hd
  nodup_ne hd'
  obtain ⟨⟨hru, hrc⟩, huc⟩ := hd'
  intro ds
  induction h : (ds.map Dat.size).sum using Nat.strong_induction_on generalizing ds with
  | _ n ih =>
  intro σ hr hc
  rcases ds with _ | ⟨_ | ⟨a, b⟩, ds'⟩
  · simp only [List.map_nil, List.flatten_nil, List.nil_append, List.length_nil,
      List.replicate_zero, List.sum_nil] at hr hc h ⊢
    refine (Runs.loopDone hc).of_eq ?_ (by omega)
    prog_ext
  · simp only [List.map_cons, Dat.ser_nil, List.flatten_cons, List.cons_append,
      List.nil_append, List.length_cons, List.replicate_succ, List.sum_cons,
      Dat.size_nil] at hr hc h
    have hb : Runs (treeBody r u cnt) σ _ 5 :=
      (Runs.caseF hr ((runs_pop r σ).seq ((runs_push u false _).seq (runs_pop cnt _)))).mono
        (by omega)
    refine (Runs.loopStep (by simp [hc]) hb (ih _ (by omega) ds' rfl _ ?_ ?_)).of_eq ?_
      (by omega)
    · simp [hr, hrc, hru]
    · simp [hc, huc, hrc]
    simp only [List.map_cons, Dat.ser_nil, List.flatten_cons, List.reverse_append,
      List.append_assoc]
    prog_ext
  · simp only [List.map_cons, Dat.ser_cons, List.flatten_cons, List.cons_append,
      List.length_cons, List.replicate_succ, List.sum_cons, Dat.size_cons] at hr hc h
    have hb : Runs (treeBody r u cnt) σ _ 5 :=
      (Runs.caseT hr ((runs_pop r σ).seq ((runs_push u true _).seq (runs_push cnt true _)))).mono
        (by omega)
    refine (Runs.loopStep (by simp [hc]) hb
      (ih ((a :: b :: ds').map Dat.size).sum (by simp; omega) _ rfl _ ?_ ?_)).of_eq
      ?_ ?_
    · simp [hr, hrc, hru]
    · simp [hc, huc, hrc, List.replicate_succ]
    · simp only [List.map_cons, Dat.ser_cons, List.flatten_cons, List.reverse_append,
        List.append_assoc, List.reverse_cons, List.cons_append, List.nil_append]
      prog_ext
    · simp only [List.map_cons, List.sum_cons]; omega

/-- **Parsing one tree.** `treeMove r s cnt u` moves the tree serialized at the top of `r` in
front of `s`. -/
theorem runs_treeMove {r s cnt u : ℕ} (hd : [r, s, cnt, u].Nodup) (d : Dat) (rest : List Bool)
    (σ : Store) (hr : σ r = d.ser ++ rest) (hc : σ cnt = []) (hu : σ u = []) :
    Runs (treeMove r s cnt u) σ (update (update σ r rest) s (d.ser ++ σ s))
      (13 * d.size + 3) := by
  have hd' := hd
  nodup_ne hd'
  obtain ⟨⟨hrs, hrc, hru⟩, ⟨hsc, hsu⟩, hcu⟩ := hd'
  have h1 := runs_push cnt true σ
  have h2 := runs_treeLoop (r := r) (u := u) (cnt := cnt) (by simp [hru, hrc, hcu.symm]) rest [d]
    (update σ cnt (true :: σ cnt)) (by simp [hr, hrc]) (by simp [hc])
  have h3 := runs_moveRev (r := u) (s := s) (Ne.symm hsu) (update (update (update
    (update σ cnt (true :: σ cnt)) r rest) cnt []) u ((List.map Dat.ser [d]).flatten.reverse ++
      update σ cnt (true :: σ cnt) u))
  refine (h1.seq (h2.seq h3)).of_eq ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    prog_ext
  · simp [hu, hcu.symm]; omega

/-- Parse one tree off `r` and discard it; scratch `t`, `cnt`, `u`. -/
def treeDrop (r t cnt u : ℕ) : Prog := treeMove r t cnt u ;; clear t

theorem runs_treeDrop {r t cnt u : ℕ} (hd : [r, t, cnt, u].Nodup) (d : Dat) (rest : List Bool)
    (σ : Store) (hr : σ r = d.ser ++ rest) (ht : σ t = []) (hc : σ cnt = []) (hu : σ u = []) :
    Runs (treeDrop r t cnt u) σ (update σ r rest) (16 * d.size + 5) := by
  have hd' := hd
  nodup_ne hd'
  obtain ⟨⟨hrt, hrc, hru⟩, ⟨htc, htu⟩, hcu⟩ := hd'
  refine ((runs_treeMove hd d rest σ hr hc hu).seq (runs_clear t _)).of_eq ?_ ?_
  · prog_ext
  · simp [ht, hrt.symm]; omega

/-! ### Fixed-register programs for pairs -/

/-- First projection of a pair (registers `0`–`3`). -/
def fstProg : Prog := (pop 0 ;; treeMove 0 1 2 3) ;; clear 0 ;; move 1 0 2

/-- Second projection of a pair (registers `0`–`3`). -/
def sndProg : Prog := (pop 0 ;; treeMove 0 1 2 3) ;; clear 1

/-- Common prefix: split a pair in register `0` into `0` (second) and `1` (first). -/
theorem runs_popMove (a b : Dat) (σ : Store) (h0 : σ 0 = true :: (a.ser ++ b.ser))
    (h1 : σ 1 = []) (h2 : σ 2 = []) (h3 : σ 3 = []) :
    Runs (pop 0 ;; treeMove 0 1 2 3) σ (update (update σ 0 b.ser) 1 a.ser)
      (13 * a.size + 4) := by
  have e2 := runs_treeMove (r := 0) (s := 1) (cnt := 2) (u := 3) (by decide) a b.ser
    (update σ 0 (σ 0).tail) (by simp [h0]) (by simp [h2]) (by simp [h3])
  refine ((runs_pop 0 σ).seq e2).of_eq ?_ (by omega)
  prog_ext

theorem runs_fstProg (a b : Dat) (σ : Store) (h0 : σ 0 = true :: (a.ser ++ b.ser))
    (h1 : σ 1 = []) (h2 : σ 2 = []) (h3 : σ 3 = []) :
    Runs fstProg σ (update σ 0 a.ser) (28 * (a.size + b.size) + 10) := by
  have e3 := runs_clear 0 (update (update σ 0 b.ser) 1 a.ser)
  have e4 := runs_move (r := 1) (s := 0) (t := 2) (by decide)
    (update (update (update σ 0 b.ser) 1 a.ser) 0 []) (by simp [h2])
  refine ((runs_popMove a b σ h0 h1 h2 h3).seq (e3.seq e4)).of_eq ?_ ?_
  · prog_ext
  · simp; omega

theorem runs_sndProg (a b : Dat) (σ : Store) (h0 : σ 0 = true :: (a.ser ++ b.ser))
    (h1 : σ 1 = []) (h2 : σ 2 = []) (h3 : σ 3 = []) :
    Runs sndProg σ (update σ 0 b.ser) (16 * a.size + 5) := by
  refine ((runs_popMove a b σ h0 h1 h2 h3).seq (runs_clear 1 _)).of_eq ?_ ?_
  · prog_ext
  · simp; omega

/-- Equality test of the two components of a pair (registers `0`–`5`); the output is the
encoding of a `Bool`. -/
def eqProg : Prog :=
  (pop 0 ;; treeMove 0 1 2 3) ;; (eqTest 1 0 4 2 3 5 ;; clear 0 ;; clear 1) ;;
    case 4 skip (pop 4 ;; push 0 false) (pop 4 ;; pushConst 0 [true, false, false])

theorem runs_eqProg (a b : Dat) (σ : Store) (h0 : σ 0 = true :: (a.ser ++ b.ser))
    (h1 : σ 1 = []) (h2 : σ 2 = []) (h3 : σ 3 = []) (h4 : σ 4 = []) (h5 : σ 5 = []) :
    Runs eqProg σ (update σ 0 (toDat (decide (a = b))).ser) (70 * (a.size + b.size) + 50) := by
  set S1 := update (update σ 0 b.ser) 1 a.ser with hS1
  have e3 := runs_eqTest (r := 1) (s := 0) (f := 4) (a := 2) (b := 3) (c := 5) (by decide) S1
    (by simp [S1, h2]) (by simp [S1, h3]) (by simp [S1, h5])
  have hab : decide (S1 1 = S1 0) = decide (a = b) := by
    simp only [S1, update_self, update_of_ne' (show (1:ℕ) ≠ 0 by decide)]
    simp only [Dat.ser_injective.eq_iff]
  rw [hab] at e3
  have e45 := e3.seq ((runs_clear 0 _).seq (runs_clear 1 _))
  have e6 : Runs (case 4 skip (pop 4 ;; push 0 false)
      (pop 4 ;; pushConst 0 [true, false, false]))
      (update (update (update S1 4 (decide (a = b) :: S1 4)) 0 []) 1 [])
      (update σ 0 (toDat (decide (a = b))).ser) 7 := by
    have hS4 : S1 4 = [] := by simp [S1, h4]
    by_cases hab : a = b
    · simp only [hab, decide_true]
      refine (Runs.caseT (l := []) (by simp [hS4]) ((runs_pop 4 _).seq
        (runs_pushConst 0 _ _))).of_eq ?_ (by simp)
      simp only [toDat_true, Dat.ser_cons, Dat.ser_nil, List.cons_append, List.nil_append]
      prog_ext
    · simp only [hab, decide_false]
      refine (Runs.caseF (l := []) (by simp [hS4]) ((runs_pop 4 _).seq
        (runs_push 0 false _))).of_eq ?_ (by simp)
      simp only [toDat_false, Dat.ser_nil]
      prog_ext
  refine ((runs_popMove a b σ h0 h1 h2 h3).seq (e45.seq e6)).of_eq rfl ?_
  simp [S1]; omega

end Prog

end Machine

end MIPStar
