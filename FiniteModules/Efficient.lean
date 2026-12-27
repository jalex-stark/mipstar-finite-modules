import FiniteModules.Values
import FiniteModules.Decide
import FiniteModules.Gap

/-! The efficient verifier. For every recursively enumerable language there is
a one-round two-prover protocol with a polynomial-time question sampler and a
polynomial-time decision program. -/
noncomputable section
namespace FiniteModules.Poly
open MIPStar MIPStar.Machine MIPStar.Diagonal MIPStar.Language Fields

variable {α : Type} [DEnc α]

section Programs
lemma Small.pow {f : α → ℕ} (hf : Small f) (k : ℕ) : Small fun t => f t ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using Small.const 1
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

lemma Small.unary {f : α → ℕ} (hf : Small f) : PolyTime fun t => List.replicate (f t) () :=
  unary_of_bound hf.1 hf.2

variable {q n k m : α → ℕ} {w x y a b : α → List Bool}

lemma fld_poly (hk : Small k) (hm : Small m) (hw : PolyTime w) :
    PolyTime fun t => fld (k t) (m t) (w t) := (hw.listDropNat hk.1).listTakeNat hm.1

lemma false_poly (hm : Small m) : PolyTime fun t => List.replicate (m t) false :=
  (PolyTime.listReplicate hm.unary (PolyTime.const false)).congr fun t => by
    rw [List.length_replicate]

lemma range_poly (hn : Small n) : PolyTime fun t => List.range (n t) :=
  (PolyTime.listRange hn.unary).congr fun t => by rw [List.length_replicate]

lemma head_poly (hw : PolyTime w) : PolyTime fun t => (w t).headD false :=
  hw.listHeadD (PolyTime.const false)

lemma mask_poly (hq : Small q) (hn : Small n) (hw : PolyTime w) :
    PolyTime fun t => mask (q t) (n t) (w t) := by
  have hl : Small fun t => q t + 1 := hq.add (Small.const 1)
  have h : PolyTime fun p : α × ℕ => erase (q p.1) (fld (p.2*(q p.1+1)) (q p.1+1) (w p.1)) := by
    have hf : PolyTime fun p : α × ℕ => fld (p.2*(q p.1+1)) (q p.1+1) (w p.1) :=
      ((hw.comp PolyTime.fst).listDropNat
        (PolyTime.snd.natMul (hl.1.comp PolyTime.fst))).listTakeNat (hl.1.comp PolyTime.fst)
    exact (PolyTime.cond (head_poly hf) hf ((false_poly hl).comp PolyTime.fst)).congr
      fun p => by
        unfold erase
        cases (fld (p.2*(q p.1+1)) (q p.1+1) (w p.1)).headD false <;> rfl
  exact PolyTime.listFlatMap (range_poly hn) h

lemma draw_poly (hq : Small q) (hn : Small n) (hw : PolyTime w) :
    PolyTime fun t => Fields.draw (q t) (n t) (w t) := by
  have hs : Small fun t => n t * (q t + 1) := hn.mul (hq.add (Small.const 1))
  exact ((mask_poly hq hn hw).listAppend (false_poly hs)).pair
    ((mask_poly hq hn (hw.listDropNat hs.1)).listAppend (false_poly hs))

lemma read_poly (hw : PolyTime w) : PolyTime fun t => Fields.read (w t) :=
  (PolyTime.cond (head_poly hw) (PolyTime.some hw.listTail.natOfBits) PolyTime.none).congr
    fun t => by unfold Fields.read; cases (w t).headD false <;> rfl

lemma pass_poly : PolyTime fun p : List Play × (Option ℕ × Option ℕ × ℕ × ℕ) =>
    Fields.pass p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  let T := List Play × (Option ℕ × Option ℕ × ℕ × ℕ)
  have h : PolyTime fun p : (T × ℕ) × ℕ =>
      !(p.1.1.1.any fun u => decide (u = (p.1.2,p.2,p.1.1.2.2.2.1,p.1.1.2.2.2.2))) := by
    have ht : PolyTime fun p : (T × ℕ) × ℕ => p.1.1 := PolyTime.fst.comp PolyTime.fst
    have hr : PolyTime fun p : (T × ℕ) × ℕ => p.1.1.2.2.2 :=
      (PolyTime.snd.comp (PolyTime.snd.comp PolyTime.snd)).comp ht
    have hz : PolyTime fun p : (T × ℕ) × ℕ => ((p.1.2,p.2,p.1.1.2.2.2) : Play) :=
      (PolyTime.snd.comp PolyTime.fst).pair (PolyTime.snd.pair hr)
    exact (PolyTime.listAny (PolyTime.fst.comp ht)
      (p := fun s : ((T × ℕ) × ℕ) × Play => decide (s.2 = (s.1.1.2,s.1.2,s.1.1.1.2.2.2)))
      (PolyTime.snd.eq (hz.comp PolyTime.fst))).not
  have h₂ : PolyTime fun p : T × ℕ => match p.1.2.2.1 with
      | none => true
      | some y => !(p.1.1.any fun u => decide (u = (p.2,y,p.1.2.2.2.1,p.1.2.2.2.2))) :=
    (PolyTime.optionCasesOn ((PolyTime.fst.comp (PolyTime.snd.comp PolyTime.snd)).comp PolyTime.fst)
      (PolyTime.const true) h).congr fun p => by
        rcases p with ⟨⟨v,o,_|y,a,b⟩,x⟩ <;> rfl
  refine (PolyTime.optionCasesOn (PolyTime.fst.comp PolyTime.snd) (PolyTime.const true) h₂).congr ?_
  rintro ⟨v,_|x,_|y,a,b⟩ <;> try rfl
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Fields.pass,Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
  exact ⟨fun h hm => h _ hm rfl,fun h u hu e => h (e ▸ hu)⟩

lemma test_poly {v : α → List Play} (hq : Small q) (hn : Small n) (hv : PolyTime v)
    (hx : PolyTime x) (hy : PolyTime y) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun t => test (q t) (n t) (v t) (x t) (y t) (a t) (b t) := by
  have hl : PolyTime fun p : α × ℕ => q p.1 + 1 := (hq.1.comp PolyTime.fst).natSucc
  have field {w : α → List Bool} (hw : PolyTime w) {m : α × ℕ → ℕ} (hm : PolyTime m) :
      PolyTime fun p : α × ℕ => fld (p.2*m p) (m p) (w p.1) :=
    ((hw.comp PolyTime.fst).listDropNat (PolyTime.snd.natMul hm)).listTakeNat hm
  exact PolyTime.listAll (range_poly hn) (pass_poly.comp ((hv.comp PolyTime.fst).pair
    ((read_poly (field hx hl)).pair ((read_poly (field hy hl)).pair
      ((field ha (PolyTime.const 3)).natOfBits.pair (field hb (PolyTime.const 3)).natOfBits)))))

lemma pad_poly {N : α → ℕ} {v : α → List Play} (hN : PolyTime N) (hv : PolyTime v) :
    PolyTime fun t => Carry.pad (N t) (v t) := by
  have hs : PolyTime fun t => Grid.size (v t) :=
    (PolyTime.listSum (PolyTime.listMap hv ((PolyTime.fst.comp PolyTime.snd).natAdd
      (PolyTime.fst.comp (PolyTime.snd.comp PolyTime.snd))))).natSucc
  exact PolyTime.listCons ((hN.natSub hs).pair (PolyTime.const _)) hv
end Programs

lemma test_clip {q n L : ℕ} (v : List Play) (x y a b : List Bool)
    (h₁ : n*(q+1) ≤ L) (h₂ : n*3 ≤ L) :
    test q n v (x.take L) (y.take L) (a.take L) (b.take L) = test q n v x y a b := by
  unfold test
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  refine forall₂_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  have e₁ : i*(q+1)+(q+1) ≤ L := by
    have := Nat.mul_le_mul_right (q+1) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega
  have e₂ : i*3+3 ≤ L := by omega
  rw [fld_take e₁,fld_take e₁,fld_take e₂,fld_take e₂]

lemma timer_mono {k c : ℕ} (h : k ≤ c) (z : List Bool) :
    (timer k z).length ≤ (timer c z).length := by
  rw [timer,timer,List.length_replicate,List.length_replicate]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right (Nat.succ_pos _) h)

/-- A list game sampled and tested by polynomial-time programs. -/
theorem protocol {q n : List Bool → ℕ} {v : List Bool → List Play} (hq : Small q) (hn : Small n)
    (hv : PolyTime v) (size : ∀ z, Grid.size (v z) = 2^q z) :
    ∃ W : Protocol, ∀ z, (W.game z).qValue = (repeated (Grid.game (v z)) (n z)).qValue ∧
      (Perfect (Grid.game (v z)) → Perfect (W.game z)) := by
  have hs : Small fun z => n z * (q z + 1) := hn.mul (hq.add (Small.const 1))
  obtain ⟨k,hk⟩ := raw_bound (hs.2.add (hn.2.mul (PolyBound.const 3)))
  let J : Input Word → Bool := fun i =>
    test (q i.2.2.2.2) (n i.2.2.2.2) (v i.2.2.2.2) i.1 i.2.1 i.2.2.1 i.2.2.2.1
  have hz : PolyTime fun i : Input Word => i.2.2.2.2 :=
    PolyTime.snd.comp (PolyTime.snd.comp (PolyTime.snd.comp PolyTime.snd))
  have sm {f : List Bool → ℕ} (hf : Small f) : Small fun i : Input Word => f i.2.2.2.2 :=
    ⟨hf.1.comp hz,hf.2.comp hz.sizeBound⟩
  have hJ : PolyTime J := test_poly (sm hq) (sm hn) (hv.comp hz) PolyTime.fst
    (PolyTime.fst.comp PolyTime.snd) (PolyTime.fst.comp (PolyTime.snd.comp PolyTime.snd))
    (PolyTime.fst.comp (PolyTime.snd.comp (PolyTime.snd.comp PolyTime.snd)))
  have big (z : List Bool) : n z*(q z+1) + n z*3 ≤ (timer k z).length := by
    rw [timer,List.length_replicate]; exact hk z
  obtain ⟨D,c,hc,hD⟩ := decider J hJ k k fun z x y a b L hL => by
    have := big z
    exact test_clip (q := q z) (n := n z) _ _ _ _ _ (by omega) (by omega)
  have hf : Small fun p : Word × Word => q p.1 :=
    ⟨hq.1.comp PolyTime.fst,hq.2.comp PolyTime.fst.sizeBound⟩
  have hg : Small fun p : Word × Word => n p.1 :=
    ⟨hn.1.comp PolyTime.fst,hn.2.comp PolyTime.fst.sizeBound⟩
  let W : Protocol := {
    coins := fun z => List.replicate (n z*(q z+1)+n z*(q z+1)) ()
    sample := fun p => Fields.draw (q p.1) (n p.1) p.2
    clock := timer c
    check := D
    coins_time := (hs.add hs).unary
    sample_time := draw_poly hf hg PolyTime.snd
    clock_time := polyTime_timer c
    lengths := fun z r hr => by
      rw [List.length_replicate] at hr ⊢
      dsimp only
      constructor
      · rw [Fields.draw,List.length_append,mask_length _ _ _ (by omega),List.length_replicate]
      · rw [Fields.draw,List.length_append,mask_length _ _ _ (by rw [List.length_drop]; omega),
          List.length_replicate]
    halts := fun z x y a b => (hD z x y a b).1 }
  have ht (z) : n z*3 ≤ (W.clock z).length := by
    have := big z
    exact (show n z*3 ≤ (timer k z).length by omega).trans (timer_mono hc z)
  have ha (z x y a b) : W.accepts z x y a b = test (q z) (n z) (v z) x y a b :=
    Bool.eq_iff_iff.mpr ((W.accepts_iff z x y a b).trans (hD z x y a b).2)
  exact ⟨W,fun z => ⟨
    value_eq W z (size z) (List.length_replicate ..) (fun r _ => rfl) (ht z) (ha z),
    perfect W z (size z) (List.length_replicate ..) (fun r _ => rfl) (ht z) (ha z)⟩⟩

/-- One polynomial-time verifier for a recursively enumerable language. Members
have a perfect finite-dimensional strategy, and nonmembers value at most 1/2. -/
theorem verifier {L : List Bool → Prop} (hL : REPred L) :
    ∃ W : Protocol, ∀ z, (L z → Perfect (W.game z)) ∧ (¬L z → (W.game z).qValue ≤ 1/2) := by
  obtain ⟨V,K,hV,hK,h⟩ := language_gap hL
  obtain ⟨d,hd⟩ := raw_bound hK
  obtain ⟨M,hM⟩ := amplify_no
  let R := fun z : List Bool => (timer d z).length
  let q := fun z => Nat.size (R z)
  let N := fun z => 2^q z
  let n := fun z => M*((N z)^3)^18
  have hR : Small R := Small.length (polyTime_timer d)
  have hq : Small q := ⟨hR.1.natSize,hR.2.mono fun z => Nat.size_le.mpr Nat.lt_two_pow_self⟩
  have hN₂ (z) : N z ≤ 2*R z + 1 := by
    change 2^Nat.size (R z) ≤ _
    rcases Nat.eq_zero_or_pos (R z) with h | h
    · simp [h]
    · have h₁ := Nat.size_pos.mpr h
      have h₂ : 2^(Nat.size (R z)-1) ≤ R z := Nat.lt_size.mp (by omega)
      have h₃ : 2^Nat.size (R z) = 2*2^(Nat.size (R z)-1) := by
        rw [← pow_succ',Nat.sub_add_cancel h₁]
      omega
  have hN : Small N := by
    refine ⟨(PolyTime.natTwoPowUnary hq.unary).congr fun z => ?_,
      (((PolyBound.const 2).mul hR.2).add (PolyBound.const 1)).mono hN₂⟩
    rw [List.length_replicate]
  have hn : Small n := (Small.const M).mul ((hN.pow 3).pow 18)
  have hKN (z) : K z ≤ N z := by
    have h₁ : K z ≤ R z := by
      change _ ≤ (timer d z).length
      rw [timer,List.length_replicate]; exact hd z
    exact h₁.trans (Nat.lt_size_self (R z)).le
  have hs (z) : Grid.size (V z) ≤ N z := (h z).2.1.trans (hKN z)
  obtain ⟨W,hW⟩ := protocol hq hn (pad_poly hN.1 hV) fun z => Carry.pad_size (hs z)
  refine ⟨W,fun z => ⟨fun hz => ?_,fun hz => ?_⟩⟩
  · exact (hW z).2 (Carry.pad_yes ((h z).2.2.1 hz))
  · rw [(hW z).1]
    have hK₀ : (0:ℝ) < K z := by exact_mod_cast (h z).1
    have hN₀ : (0:ℝ) < N z := by exact_mod_cast (h z).1.trans_le (hKN z)
    have h₁ : (Grid.game (V z)).qValue ≤ 1 - 1/(N z:ℝ) := by
      refine ((h z).2.2.2 hz).trans ?_
      have := one_div_le_one_div_of_le hK₀ (show (K z:ℝ) ≤ N z by exact_mod_cast hKN z)
      linarith
    have h₂ := Carry.pad_no (hs z) hN₀ h₁
    refine hM _ rfl rfl (Grid.pos _).ne' ((N z)^3) (by positivity) ?_
    rw [show (((N z)^3 : ℕ) : ℝ) = (N z:ℝ)^2*N z by push_cast; ring]
    exact h₂

theorem oneRound_of_re {L : List Bool → Prop} (hL : REPred L) : OneRound L := by
  obtain ⟨W,hW⟩ := verifier hL
  exact ⟨W,fun z => ⟨fun hz => perfect_value ((hW z).1 hz),(hW z).2⟩⟩

/-- One polynomial-time verifier for the halting problem, reading the number of
the program in binary, least significant digit first. -/
def EfficientVerifier : Prop :=
  ∃ W : Protocol, ∀ c : Nat.Partrec.Code,
    ((c.eval 0).Dom → Perfect (W.game (Nat.bits (Encodable.encode c)))) ∧
    (¬(c.eval 0).Dom → (W.game (Nat.bits (Encodable.encode c))).qValue ≤ 1/2)

theorem halting_verifier : EfficientVerifier := by
  let f : List Bool → Nat.Partrec.Code := fun z => Denumerable.ofNat _ (bitsVal z)
  have hf : Computable f := (Computable.ofNat Nat.Partrec.Code).comp
    (computable_of_polyTime PolyTime.id.natOfBits)
  have hr : REPred fun z => ((f z).eval 0).Dom :=
    Partrec.dom_re (Nat.Partrec.Code.eval_part.comp hf (Computable.const 0))
  obtain ⟨W,hW⟩ := verifier hr
  refine ⟨W,fun c => ?_⟩
  have h : f (Nat.bits (Encodable.encode c)) = c := by
    simp only [f,bitsVal_bits,Denumerable.ofNat_encode]
  simpa only [h] using hW (Nat.bits (Encodable.encode c))

/-- **MIP* = RE** for two provers, one round and a polynomial-time verifier. -/
theorem mipstar_eq_re (L : List Bool → Prop) : OneRound L ↔ REPred L :=
  ⟨re_of_oneRound,oneRound_of_re⟩

end FiniteModules.Poly
