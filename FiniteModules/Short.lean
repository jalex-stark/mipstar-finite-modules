import FiniteModules.Balanced
import FiniteModules.TrueRows

/-! The layout with balanced words. It differs from `Spelling.layout` only in
its spelling, both spellings have the same values, and the tests see only
values. Hence every finite solution carries over. -/
noncomputable section
namespace FiniteModules.Balanced
open Elementary Blocks Spelling Sec4.Characters Sec7
open Sec5.Linearize (K Presented monomial)
open Improve.Bit.Canonical (Index)
attribute [local simp] α β ζ last top

variable {m : ℕ} {O S F R T : Type} [Field F]

def start (i : Fin m) (w : List S) : Script m S F :=
  Spelling.comm (Spelling.comm (single (A i,1)) az) (mid w)

def finish (i : Fin m) (w : List S) : Script m S F :=
  Spelling.comm (Spelling.comm (start i w) az) (single (E,1))

def spell (w : List S) (v : V m) : Script m S F :=
  (List.finRange m).flatMap fun i => if v i = 0 then [] else finish i w

def layout (a : Index m) {l h : ℕ} (r : Fin h → Script m S F)
    (t : Fin l → List (Symbols m S)) : Layout m S (H m S F) :=
  { Spelling.layout a r t with spell := spell }

section Value
variable [Ring R] [Algebra K R] [Algebra F R]
    {eqs : O → List S × Option (List S)} (φ : Presented eqs →+* R)

lemma finish_val (i : Fin m) (w : List S) :
    eval (U φ F m) (finish i w) = t (top i) last (value φ w) := by
  have h₁ := transport (U φ F m) (by simp) (by simp) (by simp) (A_val φ i 1) (az_val φ)
  have h₂ := transport (U φ F m) (by simp) (by simp) (by simp) h₁ (mid_val φ w)
  have h₃ := transport (U φ F m) (by simp) (by simp) (by simp) h₂ (az_val φ)
  rw [finish,start,transport _ (by simp) (by simp) (by simp) h₃ (E_val φ)]
  simp only [map_one,one_mul,mul_one]

theorem spell_val (w : List S) (v : V m) :
    eval (U φ F m) (spell w v) = eval (U φ F m) (Spelling.spell w v) := by
  unfold spell Spelling.spell
  induction List.finRange m with
  | nil => simp only [List.flatMap_nil]
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,append,append,ih]
    congr 1
    by_cases hi : v i = 0
    · simp only [if_pos hi]
    · simp only [if_neg hi]
      rw [finish_val,Spelling.finish_val]

variable (a : Index m) {l h : ℕ} (r : Fin h → Script m S F)
    (t : Fin l → List (Symbols m S)) (w : List S)
    [Fintype (Model.GroupOf m R)] [DecidableEq (Model.GroupOf m R)]

lemma same_sign : (Model.trial a φ w F).Z (layout a r t) w =
    (Model.trial a φ w F).Z (Spelling.layout a r t) w := by
  funext j
  unfold Trial.Z Layout.sign
  split
  · rfl
  · rw [Model.aux_word,Model.aux_word]
    exact congrArg _ (spell_val φ _ _)

theorem pass [Fintype (H m S F)]
    (h : (Model.trial a φ w F).Pass (Spelling.layout a r t) w 0) :
    (Model.trial a φ w F).Pass (layout a r t) w 0 := by
  unfold Trial.Pass at h ⊢
  rw [same_sign]
  exact h
end Value

theorem realize {l h : ℕ} [Algebra K F] [Finite F] [Fintype S]
    [Fintype (H m S F)] [Finite O] (eqs : O → List S × Option (List S))
    (a : Index m) (r : Fin h → Script m S F) (v : Fin l → TrueRows.RowSet eqs m)
    (hr : ∀ (G : Type) [Group G] (u : H m S F → G), Heis.Laws u →
      Present.Holds u (Prepared.presentation r)) :
    Realize eqs (layout a r (fun j => TrueRows.rows eqs m (v j))) := by
  classical
  intro w hw
  obtain ⟨B,ringB,finB,binB,algB,φ,hφ⟩ := FiniteImage.extend F hw
  letI : Fintype (Model.GroupOf m B) := Fintype.ofFinite _
  exact ⟨Model.GroupOf m B,inferInstance,inferInstance,inferInstance,Model.trial a φ w F,
    pass φ a r _ w
      (Model.pass a r _ φ w (hr _ _ (Blocks.laws φ)) (TrueRows.true_in_model eqs φ v) hφ)⟩

section Length
theorem finish_length (i : Fin m) (w : List S) :
    (finish (F := F) i w).length ≤ 1186*(w.length+1)^2 := by
  have h := mid_length (m := m) (F := F) w
  have : 1 ≤ (w.length+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  simp only [finish,start,az,comm_length,single,List.length_singleton]
  omega

/-- Every expanded sign word has quadratic length. -/
theorem spell_length (w : List S) (v : V m) :
    (spell (F := F) w v).length ≤ m*(1186*(w.length+1)^2) := by
  have h (l : List (Fin m)) : (l.flatMap fun i => if v i = 0 then [] else
      finish (F := F) i w).length ≤ l.length*(1186*(w.length+1)^2) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      refine Nat.add_le_add ih ?_
      split
      · simp
      · exact finish_length i w
  have := h (List.finRange m)
  rwa [List.length_finRange] at this
end Length

section Computable
open Primrec
variable {X : Type} [Primcodable X] [Primcodable T]

theorem sweep_primrec {f : X → X → X} (hf : Primrec₂ f) : Primrec (sweep f) := by
  have hs : Primrec₂ (step f) := by
    have hn : Primrec (fun p : X × (Option X × List X) => ((some p.1,p.2.2) : Option X × List X)) :=
      (option_some.comp fst).pair (snd.comp snd)
    have hy : Primrec₂ (fun (p : X × (Option X × List X)) (y : X) =>
        ((none,f p.1 y :: p.2.2) : Option X × List X)) :=
      .mk ((const none).pair (list_cons.comp (hf.comp (fst.comp fst) snd)
        (snd.comp (snd.comp fst))))
    refine (option_casesOn (fst.comp snd) hn hy).of_eq ?_
    rintro ⟨x,_|y,o⟩ <;> rfl
  exact list_foldr (h := fun _ p => step f p.1 p.2) .id (const _)
    (.mk (hs.comp (fst.comp snd) (snd.comp snd)))

theorem pair_primrec {f : X → X → X} (hf : Primrec₂ f) : Primrec (pair f) := by
  have hl : Primrec (Option.toList : Option X → List X) :=
    (option_casesOn .id (const []) (g := fun _ x => [x])
      (.mk (list_cons.comp snd (const [])))).of_eq
      fun o => by cases o <;> rfl
  exact list_append.comp (hl.comp (fst.comp (sweep_primrec hf))) (snd.comp (sweep_primrec hf))

variable [Finite S] [Primcodable S] [Primcodable (H m S F)]

omit [Field F] [Finite S] [Primcodable S] in
theorem join_primrec : Primrec₂ (join (m := m) (S := S) (F := F)) := by
  have at' (i j : Fin 3) : Primrec (fun x : Cell m S F => x i j) :=
    fin_app.comp (fin_app.comp .id (const i)) (const j)
  apply Primrec₂.mk
  apply fin_curry.mpr
  refine (fin_curry₁.mpr fun i => ?_).swap
  apply fin_curry.mpr
  refine (fin_curry₁.mpr fun j => ?_).swap
  exact comm_primrec ((at' _ _).comp fst) ((at' _ _).comp snd)

theorem mid_primrec : Primrec (mid (F := F) (m := m) (S := S)) := by
  have hr : Primrec (fun w : List S => rounds join w.length (w.map (letter (m := m) (F := F)))) :=
    nat_iterate list_length (Printing.map_fixed _) (.mk ((pair_primrec join_primrec).comp snd))
  have hc : Primrec (cell (F := F) (m := m) (S := S)) :=
    (option_getD.comp (list_head?.comp hr) (const unit)).of_eq fun w => by
      rw [cell]; cases rounds join w.length (w.map (letter (m := m) (F := F))) <;> rfl
  exact fin_app.comp (fin_app.comp hc (const 2)) (const 0)

theorem spell_primrec (v : V m) : Primrec (fun w : List S => spell (F := F) w v) := by
  unfold spell
  induction List.finRange m with
  | nil => exact const []
  | cons i l ih =>
    simp only [List.flatMap_cons]
    by_cases hi : v i = 0
    · simp only [if_pos hi,List.nil_append]; exact ih
    · simp only [if_neg hi]
      exact list_append.comp (comm_primrec (comm_primrec (comm_primrec (const _) mid_primrec)
        (const _)) (const _)) ih
end Computable

theorem printable [Fintype S] [Finite F] (a : Index m) {l h : ℕ} (r : Fin h → Script m S F)
    (t : Fin l → List (Symbols m S)) : Printable (layout a r t) := by
  letI : Primcodable S := finiteCoding _
  letI : Fintype (H m S F) := Fintype.ofFinite _
  letI : Primcodable (H m S F) := finiteCoding _
  refine ⟨Encodable.encode,Encodable.encode_injective,fun w hw v => ?_⟩
  exact (Printing.map_fixed Encodable.encode).to_comp.comp
    ((spell_primrec (F := F) v).to_comp.comp (Printing.numbered hw))

end FiniteModules.Balanced
