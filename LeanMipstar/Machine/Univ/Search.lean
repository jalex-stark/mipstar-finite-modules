import LeanMipstar.Machine.Univ.Prim

/-!
# Unbounded search

Given a program family `Pg` computing a binary function `g` (`Univ.Computes`), the program
`Univ.search Pg wg X O b` reads `x` (unary) from register `X` and tries `k = 0, 1, 2, …` until
`g (k, x) ≠ 0`; it then writes `g (k, x) - 1` (unary) into the output register `O`.

Work registers (all at or above the base `b`): `K = b` holds the counter `k`, `F = b + 1` is the
loop flag (`[true]` while searching), `H = b + 2` receives `g (k, x)`, `T = b + 3` is scratch for
`move`, and `[b + 4, b + 4 + wg)` is the work area of `Pg`.

* `Univ.search_spec`: if some `k` has `g (k, x) ≠ 0`, the search terminates with
  `g (Nat.find _, x) - 1` in `O`, every register below `b` or at or above `b + 4 + wg` other
  than `O` unchanged.
* `Univ.search_dom`: if the search terminates, some `k` has `g (k, x) ≠ 0`.
-/

namespace MIPStar

namespace Machine

namespace Univ

open Prog Function

/-- A binary function on vectors, applied to two numbers. -/
def app2 (g : List.Vector ℕ 2 → ℕ) (k x : ℕ) : ℕ := g (k ::ᵥ x ::ᵥ List.Vector.nil)

theorem Ex.push' (r : ℕ) (c : Bool) (σ : Store) : Ex (push r c) σ (update σ r (c :: σ r)) :=
  ⟨1, .push r c σ⟩

theorem Ex.pop' (r : ℕ) (σ : Store) : Ex (pop r) σ (update σ r (σ r).tail) :=
  ⟨1, .pop r σ⟩

theorem Ex.caseNil' {r : ℕ} {a b c : Prog} {σ σ' : Store} (hr : σ r = []) (h : Ex a σ σ') :
    Ex (case r a b c) σ σ' :=
  let ⟨_, e⟩ := h; ⟨_, .caseNil hr e⟩

theorem Ex.caseT' {r : ℕ} {a b c : Prog} {σ σ' : Store} {l : List Bool}
    (hr : σ r = true :: l) (h : Ex c σ σ') : Ex (case r a b c) σ σ' :=
  let ⟨_, e⟩ := h; ⟨_, .caseT hr e⟩

/-- One round of the search: compute `g (k, x)` into `H`; if it is `0`, increment `k`;
otherwise move `g (k, x) - 1` into `O` and clear the loop flag. -/
def searchBody (Pg : (Fin 2 → ℕ) → ℕ → ℕ → Prog) (wg X O b : ℕ) : Prog :=
  clearRange (b + 4) wg ;; Pg ![b, X] (b + 2) (b + 4) ;;
    case (b + 2) (push b true) skip (pop (b + 2) ;; move (b + 2) O (b + 3) ;; pop (b + 1))

/-- Unbounded search for the least `k` with `g (k, x) ≠ 0` (see the module docstring). -/
def search (Pg : (Fin 2 → ℕ) → ℕ → ℕ → Prog) (wg X O b : ℕ) : Prog :=
  push (b + 1) true ;; loop (b + 1) (searchBody Pg wg X O b)

/-- One round of the search. -/
theorem searchBody_spec {g : List.Vector ℕ 2 → ℕ} {wg : ℕ} {Pg : (Fin 2 → ℕ) → ℕ → ℕ → Prog}
    (hg : Computes g wg Pg) {X O b : ℕ} (hX : X < b) (hO : O < b) (hXO : X ≠ O) {τ : Store}
    {k x : ℕ} (hK : τ b = unary k) (hx : τ X = unary x) (hF : τ (b + 1) = [true])
    (hH : τ (b + 2) = []) (hT : τ (b + 3) = []) (hOe : τ O = []) :
    ∃ τ', Ex (searchBody Pg wg X O b) τ τ' ∧
      (∀ r, r ≠ O → (r < b ∨ b + 4 + wg ≤ r) → τ' r = τ r) ∧ τ' (b + 2) = [] ∧
      τ' (b + 3) = [] ∧
      (app2 g k x = 0 → τ' b = unary (k + 1) ∧ τ' (b + 1) = [true] ∧ τ' O = []) ∧
      (app2 g k x ≠ 0 → τ' (b + 1) = [] ∧ τ' O = unary (app2 g k x - 1)) := by
  have e1 := ex_clearRange (b + 4) wg τ
  set τ1 := wipe (b + 4) wg τ with hτ1
  have h1 : ∀ r, ¬ (b + 4 ≤ r ∧ r < b + 4 + wg) → τ1 r = τ r := fun r hr => by
    simp only [τ1, wipe]; rw [if_neg hr]
  obtain ⟨τ2, e2, h21, h22⟩ := hg ![b, X] (b + 2) (b + 4)
    (fun i => by fin_cases i <;> simp <;> omega) (by omega)
    (fun i => by fin_cases i <;> simp <;> omega) τ1 (k ::ᵥ x ::ᵥ List.Vector.nil)
    (fun i => by
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, List.Vector.get_cons_zero]
        rw [h1 _ (by omega), hK]
      · simp only [Fin.mk_one, Matrix.cons_val_one, List.Vector.get_cons_succ,
          Matrix.cons_val_fin_one]
        rw [h1 _ (by omega), hx]; rfl)
    (by rw [h1 _ (by omega), hH]) (fun r h1 h2 => by simp only [τ1, wipe]; rw [if_pos ⟨h1, h2⟩])
  have h2 : ∀ r, r ≠ b + 2 → (r < b + 4 ∨ b + 4 + wg ≤ r) → τ2 r = τ r := by
    intro r hr hr'; rw [h22 r hr hr', h1 r (by omega)]
  have h21' : τ2 (b + 2) = unary (app2 g k x) := h21
  have hO2 : τ2 O = [] := by rw [h2 O (by omega) (by omega), hOe]
  rcases hgk : app2 g k x with _ | c
  · rw [hgk, unary_zero] at h21'
    refine ⟨_, e1.seq (e2.seq (Ex.caseNil' h21' (Ex.push' b true τ2))), fun r hr hr' => ?_,
      ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun h => absurd rfl h⟩
    · rw [update_of_ne (by omega), h2 r (by omega) (by omega)]
    · rw [update_of_ne (by omega), h21']
    · rw [update_of_ne (by omega), h2 _ (by omega) (by omega), hT]
    · rw [update_self, h2 _ (by omega) (by omega), hK, unary_succ]
    · rw [update_of_ne (by omega), h2 _ (by omega) (by omega), hF]
    · rw [update_of_ne (by omega), hO2]
  · rw [hgk, unary_succ] at h21'
    have ea := Ex.pop' (b + 2) τ2
    set τ3 := update τ2 (b + 2) (τ2 (b + 2)).tail with hτ3
    have h3H : τ3 (b + 2) = unary c := by rw [hτ3, update_self, h21', List.tail_cons]
    have h3T : τ3 (b + 3) = [] := by
      rw [hτ3, update_of_ne (by omega), h2 _ (by omega) (by omega), hT]
    have h3O : τ3 O = [] := by rw [hτ3, update_of_ne (by omega), hO2]
    have hd : [b + 2, O, b + 3].Nodup := nodup3 (by omega) (by omega) (by omega)
    have eb := ex_of_runs (runs_move hd τ3 h3T)
    set τ4 := update (update τ3 (b + 2) []) O (τ3 (b + 2) ++ τ3 O) with hτ4
    have ec := Ex.pop' (b + 1) τ4
    refine ⟨_, e1.seq (e2.seq (Ex.caseT' h21' (ea.seq (eb.seq ec)))), fun r hr hr' => ?_,
      ?_, ?_, fun h => absurd h (by omega), fun _ => ⟨?_, ?_⟩⟩
    · rw [update_of_ne (by omega), hτ4, update_of_ne hr, update_of_ne (by omega), hτ3,
        update_of_ne (by omega), h2 r (by omega) (by omega)]
    · rw [update_of_ne (by omega), hτ4, update_of_ne (by omega), update_self]
    · rw [update_of_ne (by omega), hτ4, update_of_ne (by omega), update_of_ne (by omega), h3T]
    · rw [update_self, hτ4, update_of_ne (by omega), update_of_ne (by omega), hτ3,
        update_of_ne (by omega), h2 _ (by omega) (by omega), hF, List.tail_cons]
    · rw [update_of_ne (by omega), hτ4, update_self, h3H, h3O, List.append_nil,
        Nat.add_sub_cancel]

/-- **Search, forward direction.** -/
theorem search_spec {g : List.Vector ℕ 2 → ℕ} {wg : ℕ} {Pg : (Fin 2 → ℕ) → ℕ → ℕ → Prog}
    (hg : Computes g wg Pg) {X O b : ℕ} (hX : X < b) (hO : O < b) (hXO : X ≠ O) {σ : Store}
    {x : ℕ} (hx : σ X = unary x) (hOe : σ O = []) (hw : ∀ r, b ≤ r → r < b + 4 + wg → σ r = [])
    (h : ∃ k, app2 g k x ≠ 0) :
    ∃ σ', Ex (search Pg wg X O b) σ σ' ∧ σ' O = unary (app2 g (Nat.find h) x - 1) ∧
      ∀ r, r ≠ O → (r < b ∨ b + 4 + wg ≤ r) → σ' r = σ r := by
  classical
  set m := Nat.find h with hm
  let Out : Store → Prop := fun τ => ∀ r, r ≠ O → (r < b ∨ b + 4 + wg ≤ r) → τ r = σ r
  let I : Store → Prop := fun τ => Out τ ∧ τ (b + 2) = [] ∧ τ (b + 3) = [] ∧
    ((∃ k, k ≤ m ∧ τ b = unary k ∧ τ (b + 1) = [true] ∧ τ O = []) ∨
     (τ (b + 1) = [] ∧ τ O = unary (app2 g m x - 1)))
  let V : Store → ℕ := fun τ => (τ (b + 1)).length * (m + 1 - (τ b).length)
  have hstep : ∀ τ, I τ → τ (b + 1) ≠ [] →
      ∃ τ', Ex (searchBody Pg wg X O b) τ τ' ∧ I τ' ∧ V τ' < V τ := by
    rintro τ ⟨hout, hH, hT, ⟨k, hkm, hK, hF, hOτ⟩ | ⟨hF, -⟩⟩ hne
    swap
    · exact absurd hF hne
    have hxτ : τ X = unary x := by rw [hout X hXO (Or.inl hX), hx]
    obtain ⟨τ', e, h1, h2, h3, h4, h5⟩ := searchBody_spec hg hX hO hXO hK hxτ hF hH hT hOτ
    have hout' : Out τ' := fun r hr hr' => by rw [h1 r hr hr', hout r hr hr']
    by_cases hz : app2 g k x = 0
    · obtain ⟨hK', hF', hO'⟩ := h4 hz
      have hkm' : k < m := by
        rcases Nat.lt_or_ge k m with h' | h'
        · exact h'
        · exfalso
          have hk : k = m := le_antisymm hkm h'
          rw [hk] at hz; exact Nat.find_spec h hz
      refine ⟨τ', e, ⟨hout', h2, h3, Or.inl ⟨k + 1, hkm', hK', hF', hO'⟩⟩, ?_⟩
      simp only [V, hF, hF', hK, hK', length_unary, List.length_singleton]; omega
    · obtain ⟨hF', hO'⟩ := h5 hz
      have hkm' : k = m := le_antisymm hkm (Nat.find_min' h hz)
      refine ⟨τ', e, ⟨hout', h2, h3, Or.inr ⟨hF', by rw [hO', hkm']⟩⟩, ?_⟩
      simp only [V, hF, hF', hK, length_unary, List.length_singleton, List.length_nil]; omega
  have hF0 : σ (b + 1) = [] := hw _ (by omega) (by omega)
  have hI0 : I (update σ (b + 1) (true :: σ (b + 1))) := by
    refine ⟨fun r hr hr' => update_of_ne (by omega) _ _, ?_, ?_, Or.inl ⟨0, Nat.zero_le _, ?_,
      ?_, ?_⟩⟩
    · rw [update_of_ne (by omega)]; exact hw _ (by omega) (by omega)
    · rw [update_of_ne (by omega)]; exact hw _ (by omega) (by omega)
    · rw [update_of_ne (by omega)]; exact hw _ (by omega) (by omega)
    · rw [update_self, hF0]
    · rw [update_of_ne (by omega), hOe]
  obtain ⟨σ', e, ⟨hout, -, -, hc⟩, hfin⟩ := Ex.loop I V hstep _ hI0
  rcases hc with ⟨k, -, -, hF, -⟩ | ⟨-, hO'⟩
  · rw [hF] at hfin; exact absurd hfin (by simp)
  · exact ⟨σ', (Ex.push' (b + 1) true σ).seq e, hO', hout⟩

/-- **Search, backward direction.** If the search terminates, its target exists. -/
theorem search_dom {g : List.Vector ℕ 2 → ℕ} {wg : ℕ} {Pg : (Fin 2 → ℕ) → ℕ → ℕ → Prog}
    (hg : Computes g wg Pg) {X O b : ℕ} (hX : X < b) (hO : O < b) (hXO : X ≠ O) {σ σ' : Store}
    {x : ℕ} (hx : σ X = unary x) (hOe : σ O = []) (hw : ∀ r, b ≤ r → r < b + 4 + wg → σ r = [])
    (hex : Ex (search Pg wg X O b) σ σ') : ∃ k, app2 g k x ≠ 0 := by
  by_contra hall
  push_neg at hall
  have key : ∀ t τ k, τ b = unary k → τ X = unary x → τ (b + 1) = [true] → τ (b + 2) = [] →
      τ (b + 3) = [] → τ O = [] → ¬ Exec (loop (b + 1) (searchBody Pg wg X O b)) τ σ' t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro τ k hK hxτ hF hH hT hO' e
      cases e with
      | loopDone h0 => rw [hF] at h0; exact absurd h0 (by simp)
      | loopStep _ eb el =>
        obtain ⟨τ', e', h1, h2, h3, h4, -⟩ := searchBody_spec hg hX hO hXO hK hxτ hF hH hT hO'
        have hdet := Ex.det ⟨_, eb⟩ e'
        subst hdet
        obtain ⟨hK', hF', hO''⟩ := h4 (hall k)
        exact ih _ (by omega) _ (k + 1) hK' (by rw [h1 X hXO (Or.inl hX), hxτ]) hF' h2 h3 hO'' el
  obtain ⟨σ1, e1, ⟨t, e2⟩⟩ := hex.of_seq
  have := e1.det (Ex.push' (b + 1) true σ)
  subst this
  have hF0 : σ (b + 1) = [] := hw _ (by omega) (by omega)
  refine key t _ 0 ?_ ?_ ?_ ?_ ?_ ?_ e2
  · rw [update_of_ne (by omega)]; exact hw _ (by omega) (by omega)
  · rw [update_of_ne (by omega), hx]
  · rw [update_self, hF0]
  · rw [update_of_ne (by omega)]; exact hw _ (by omega) (by omega)
  · rw [update_of_ne (by omega)]; exact hw _ (by omega) (by omega)
  · rw [update_of_ne (by omega), hOe]

end Univ

end Machine

end MIPStar
