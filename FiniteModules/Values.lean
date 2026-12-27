import FiniteModules.Fields
import FiniteModules.Amplify

/-! A protocol that samples independent anchored questions from uniform coins
and tests each coordinate against the forbidden list has the same value as the
anchored parallel power of the table game. -/
noncomputable section
namespace FiniteModules.Fields
open MIPStar MIPStar.Tables MIPStar.Language Finset
open MIPStar.Machine (bitsVal)

/-- One coordinate of the verdict. Erased questions always pass. -/
def pass (v : List Play) : Option ℕ → Option ℕ → ℕ → ℕ → Bool
  | some x, some y, a, b => decide ((x,y,a,b) ∉ v)
  | _, _, _, _ => true

def test (q n : ℕ) (v : List Play) (x y a b : List Bool) : Bool :=
  (List.range n).all fun i => pass v (read (fld (i*(q+1)) (q+1) x)) (read (fld (i*(q+1)) (q+1) y))
    (bitsVal (fld (i*3) 3 a)) (bitsVal (fld (i*3) 3 b))

/-- Both questions for given coins. -/
def draw (q n : ℕ) (r : List Bool) : List Bool × List Bool :=
  (mask q n r ++ List.replicate (n*(q+1)) false,
    mask q n (r.drop (n*(q+1))) ++ List.replicate (n*(q+1)) false)

lemma mask_left (q n : ℕ) (u w : List Bool) (hu : u.length = n*(q+1)) :
    mask q n (u++w) = mask q n u := by
  refine List.flatMap_congr fun i hi => ?_
  have h : (i+1)*(q+1) ≤ n*(q+1) := Nat.mul_le_mul_right _ (List.mem_range.mp hi)
  rw [Nat.succ_mul] at h
  rw [fld,fld,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

section Power
variable {q : ℕ} {v : List Play}

lemma anchor_law (hv : Grid.size v = 2^q) (x y : Option (Fin (Grid.size v))) :
    ((Grid.game v).toGame.anchor half).μ x y = times q x * times q y / (2*2^q)^2 := by
  have hh : (half : ℝ) = 1/2 := rfl
  have hc : (Grid.size v : ℝ) = 2^q := by exact_mod_cast hv
  have hp : (2:ℝ)^q ≠ 0 := by positivity
  have s₁ (y : Fin (Grid.size v)) : ∑ x, (Grid.game v).toGame.w x y = 2^q := by
    change ∑ x : Fin (Grid.size v), (Grid.game v).toGame.w x y = _
    simp only [Grid.wt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hc]
  have s₂ (x : Fin (Grid.size v)) : ∑ y, (Grid.game v).toGame.w x y = 2^q := by
    change ∑ y : Fin (Grid.size v), (Grid.game v).toGame.w x y = _
    simp only [Grid.wt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hc]
  have t : (Grid.game v).toGame.total = (2^q)^2 := by rw [Grid.total,hc]
  rw [Game.μ,Game.total_anchor,t]
  cases x <;> cases y
  · rw [Game.anchor_w_none_none,t,hh]; simp only [times]; field_simp
  · rw [Game.anchor_w_none_some,s₁,hh]; simp only [times]; field_simp; ring
  · rw [Game.anchor_w_some_none,s₂,hh]; simp only [times]; field_simp; ring
  · rw [Game.anchor_w_some_some,Grid.wt,hh]; simp only [times]; field_simp; ring

lemma anchor_pass (x y : Option (Fin (Grid.size v))) (a b : Fin 8) :
    ((Grid.game v).toGame.anchor half).V x y a b =
      pass v (x.map Fin.val) (y.map Fin.val) a b := by
  cases x with
  | none => rw [Game.anchor_V_none_left]; rfl
  | some x =>
    cases y with
    | none => rw [Game.anchor_V_none_right]; rfl
    | some y =>
      rw [Game.anchor_V_some_some]
      exact dense_accept (fun _ => 1) (Grid.accept v) x y a b

lemma mask_law' {M : ℕ} (hM : M = 2^q) (n : ℕ) (f : List Bool → ℝ) :
    total (n*(q+1)) (fun w => f (mask q n w)) =
      ∑ x : Fin n → Option (Fin M), (∏ i, times q (x i)) * f (code (ask q) n x) := by
  subst hM
  exact mask_law q n f

/-- Read one question field. -/
def dig (M : ℕ) (w : List Bool) : Option (Fin M) :=
  (read w).bind fun u => if h : u < M then some ⟨u,h⟩ else none

lemma dig_read {M : ℕ} (hM : M = 2^q) {w : List Bool} (h : w.length ≤ q+1) :
    (dig M w).map Fin.val = read w := by
  unfold dig
  cases hr : read w with
  | none => rfl
  | some u =>
    have := read_lt q h hr
    simp [hM,this]

lemma dig_ask {M : ℕ} (hM : M = 2^q) (x : Option (Fin M)) : dig M (ask q x) = x := by
  subst hM
  unfold dig
  rw [read_ask]
  cases x with
  | none => rfl
  | some i => simp
end Power

section Compare
variable (W : Protocol) (z : List Bool)

abbrev Seeds := Fin (words (W.coins z).length).length

def pos (w : List Bool) : Seeds W z :=
  if h : w ∈ words (W.coins z).length then ⟨_,List.idxOf_lt_length_of_mem h⟩
  else ⟨0,by rw [length_words]; positivity⟩

lemma pos_get (w : List Bool) (h : w.length = (W.coins z).length) :
    (words (W.coins z).length).get (pos W z w) = w := by
  have hm := (mem_words _ w).mpr h
  rw [pos,dif_pos hm]
  exact List.idxOf_get _

/-- Average over the question pairs of the protocol as an average over coins. -/
theorem game_law (F : Seeds W z → Seeds W z → ℝ) :
    ∑ x, ∑ y, (W.game z).toGame.μ x y * F x y =
      total (W.coins z).length (fun r => F (pos W z (W.sample (z,r)).1)
        (pos W z (W.sample (z,r)).2)) / 2^(W.coins z).length := by
  have hs (i : Seeds W z) (t : Bool) : W.side z t i =
      pos W z (if t then (W.sample (z,(words (W.coins z).length).get i)).1
        else (W.sample (z,(words (W.coins z).length).get i)).2) := by
    have h := W.lengths z _ ((mem_words _ _).mp (List.get_mem _ i))
    unfold pos
    rw [dif_pos]
    · rfl
    · exact (mem_words _ _).mpr (by cases t <;> first | exact h.1 | exact h.2)
  have e : total (W.coins z).length (fun r => F (pos W z (W.sample (z,r)).1)
        (pos W z (W.sample (z,r)).2)) = ∑ i, F (W.side z true i) (W.side z false i) := by
    unfold total
    rw [← Fin.sum_univ_fun_getElem]
    refine sum_congr rfl fun i _ => ?_
    rw [hs,hs]
    rfl
  rw [e]
  simp only [W.distribution,div_mul_eq_mul_div]
  simp only [← sum_div]
  congr 1
  have c (x y : Seeds W z) : ((univ.filter fun i => W.side z true i = x ∧
      W.side z false i = y).card : ℝ) * F x y =
      ∑ i, if W.side z true i = x then (if W.side z false i = y then F x y else 0) else 0 := by
    rw [card_filter,Nat.cast_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases h₁ : W.side z true i = x <;> by_cases h₂ : W.side z false i = y <;> simp [h₁,h₂]
  simp only [c]
  calc
    _ = ∑ x, ∑ i, ∑ y, if W.side z true i = x then
        (if W.side z false i = y then F x y else 0) else 0 :=
      sum_congr rfl fun x _ => sum_comm
    _ = ∑ i, ∑ x, ∑ y, if W.side z true i = x then
        (if W.side z false i = y then F x y else 0) else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (W.side z true i) (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      simp

abbrev Replies := Fin (answers (W.clock z).length).length

theorem game_accepts (x y : Seeds W z) (a b : Replies W z) :
    (W.game z).toGame.V x y a b = W.accepts z ((words _).get x) ((words _).get y)
      ((answers _).get a) ((answers _).get b) := by
  have idx (x : Seeds W z) : (alphabet (W.coins z).length).index x = x := by
    apply Fin.ext
    rw [Alphabet.index_val]
    exact (nodup_words _).idxOf_getElem x.val x.isLt
  have rep (a : Replies W z) : ∃ u, (replies (W.clock z).length).index u = a ∧
      u.toList = (answers _).get a := by
    refine ⟨(replies _).index.symm a,Equiv.apply_symm_apply _ _,?_⟩
    have h : (answers _).get ((replies (W.clock z).length).index
      ((replies _).index.symm a)) = _ := List.idxOf_get _
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  obtain ⟨u,rfl,hu⟩ := rep a
  obtain ⟨w,rfl,hw⟩ := rep b
  have h := Tables.predicate (alphabet (W.coins z).length) (W.clock z).length
    (fun r => (W.sample (z,r)).1) (fun r => (W.sample (z,r)).2) (W.accepts z) x y u w
  rw [idx,idx,hu,hw] at h
  exact h

variable {q n : ℕ} {v : List Play} (hv : Grid.size v = 2^q)
  (hc : (W.coins z).length = n*(q+1)+n*(q+1))
  (hs : ∀ r, r.length = (W.coins z).length → W.sample (z,r) = draw q n r)
  (ht : n*3 ≤ (W.clock z).length)
  (ha : ∀ x y a b, W.accepts z x y a b = test q n v x y a b)

abbrev Ask (v : List Play) (n : ℕ) := Fin n → Option (Fin (Grid.size v))

/-- The word sent for a tuple of questions, and its inverse. -/
def send (q : ℕ) (x : Ask v n) : Seeds W z :=
  pos W z (code (ask q) n x ++ List.replicate (n*(q+1)) false)
def receive (q : ℕ) (x : Seeds W z) : Ask v n := fun i =>
  dig _ (fld (i*(q+1)) (q+1) ((words (W.coins z).length).get x))

def reply (a : Replies W z) : Fin n → Fin 8 := fun i =>
  ⟨bitsVal (fld (i*3) 3 ((answers (W.clock z).length).get a)),
    (Machine.natPoly_bitsVal_lt _).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (fld_length _ _ _))⟩

def codeReply (a : Fin n → Fin 8) : Replies W z :=
  if h : code (fun a : Fin 8 => digits 3 a) n a ∈ answers (W.clock z).length then
    ⟨_,List.idxOf_lt_length_of_mem h⟩
  else ⟨0,List.length_pos_of_mem ((mem_answers _ []).mpr (Nat.zero_le _))⟩

include ht in
lemma reply_code (a : Fin n → Fin 8) : reply W z (codeReply W z a) = a := by
  have hl : ∀ a : Fin 8, (digits 3 a).length = 3 := fun a => digits_length _ _
  have hm : code (fun a : Fin 8 => digits 3 a) n a ∈ answers (W.clock z).length := by
    rw [mem_answers,code_length _ hl]; exact ht
  have hg : (answers (W.clock z).length).get (codeReply W z a) =
      code (fun a : Fin 8 => digits 3 a) n a := by
    rw [codeReply,dif_pos hm]; exact List.idxOf_get _
  funext i
  apply Fin.ext
  change bitsVal (fld (i*3) 3 ((answers (W.clock z).length).get (codeReply W z a))) = _
  have h := code_fld _ hl n a [] i
  rw [List.append_nil] at h
  rw [hg,h]
  exact val_digits 3 _ (a i).isLt

include hv hc in
lemma receive_send (x : Ask v n) : receive W z q (send W z q x) = x := by
  funext i
  unfold receive send
  rw [pos_get]
  · rw [code_fld _ (ask_length q)]
    exact dig_ask hv _
  · rw [List.length_append,code_length _ (ask_length q),List.length_replicate,hc]

include hv ha in
theorem accepts_eq (x y : Seeds W z) (a b : Replies W z) :
    (W.game z).toGame.V x y a b = (repeated (Grid.game v) n).V
      (receive W z q x) (receive W z q y) (reply W z a) (reply W z b) := by
  rw [game_accepts,ha]
  apply Bool.eq_iff_iff.mpr
  rw [test,all_range']
  change _ ↔ decide (∀ i, ((Grid.game v).toGame.anchor half).V (receive W z q x i)
    (receive W z q y i) (reply W z a i) (reply W z b i) = true) = true
  rw [decide_eq_true_iff]
  refine forall_congr' fun i => ?_
  rw [anchor_pass]
  unfold receive
  rw [dig_read hv (fld_length _ _ _),dig_read hv (fld_length _ _ _)]
  rfl
where
  all_range' (n : ℕ) (f : ℕ → Bool) :
      (List.range n).all f = true ↔ ∀ i : Fin n, f i = true := by simp [Fin.forall_iff]

include hv hc hs in
theorem power_law (F : Seeds W z → Seeds W z → ℝ) :
    ∑ x, ∑ y, (W.game z).toGame.μ x y * F x y =
      ∑ x : Ask v n, ∑ y : Ask v n, (repeated (Grid.game v) n).μ x y *
        F (send W z q x) (send W z q y) := by
  rw [game_law]
  let s := n*(q+1)
  let g := fun w => pos W z (w ++ List.replicate s false)
  have h₁ : total (W.coins z).length (fun r => F (pos W z (W.sample (z,r)).1)
      (pos W z (W.sample (z,r)).2)) =
      total s fun u => total s fun w => F (g (mask q n u)) (g (mask q n w)) := by
    rw [total_congr (g := fun r => F (g (mask q n r)) (g (mask q n (r.drop s))))
      (fun r hr => by rw [hs r hr]; rfl),hc,total_add]
    refine total_congr fun u hu => total_congr fun w _ => ?_
    rw [mask_left q n u w hu]
    congr 3
    rw [show s = u.length from hu.symm,List.drop_left]
  have h₂ : (total s fun u => total s fun w => F (g (mask q n u)) (g (mask q n w))) =
      ∑ x : Ask v n, (∏ i, times q (x i)) * ∑ y : Ask v n, (∏ i, times q (y i)) *
        F (send W z q x) (send W z q y) := by
    rw [mask_law' hv n fun u => total s fun w => F (g u) (g (mask q n w))]
    refine sum_congr rfl fun x _ => ?_
    rw [mask_law' hv n fun w => F (g (code (ask q) n x)) (g w)]
    rfl
  rw [h₁,h₂,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun y _ => ?_
  have hm : (repeated (Grid.game v) n).μ x y =
      (∏ i, times q (x i)) * (∏ i, times q (y i)) / 2^(W.coins z).length := by
    change (((Grid.game v).toGame.anchor half).pow n).μ x y = _
    rw [Game.μ_pow]
    simp only [anchor_law hv]
    rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hc]
    congr 1
    rw [← pow_succ',← pow_mul,← pow_mul]
    congr 1
    ring
  rw [hm]
  ring

include hv hc hs ht ha in
/-- The protocol and the anchored power have the same entangled value. -/
theorem value_eq : (W.game z).qValue = (repeated (Grid.game v) n).qValue := by
  refine le_antisymm ?_ ?_
  · refine Carry.carry (repeated (Grid.game v) n) (W.game z).toGame (send W z q) (send W z q)
      (reply W z) (reply W z) (power_law W z hv hc hs) fun x y a b => ?_
    rw [accepts_eq W z hv ha,receive_send W z hv hc,receive_send W z hv hc]
  · refine Carry.carry (W.game z).toGame (repeated (Grid.game v) n) (receive W z q)
      (receive W z q) (codeReply W z) (codeReply W z) (fun F => ?_) fun x y a b => ?_
    · rw [power_law W z hv hc hs fun x y => F (receive W z q x) (receive W z q y)]
      simp only [receive_send W z hv hc]
      rfl
    · rw [accepts_eq W z hv ha,reply_code W z ht,reply_code W z ht]

include hv hc hs ht ha in
/-- A perfect strategy for the listed game gives one for the protocol. -/
theorem perfect (h : Perfect (Grid.game v)) : Perfect (W.game z) := by
  obtain ⟨d,e,S,h⟩ := h
  let U := S.anchorExt (0 : Fin 8) (0 : Fin 8)
  have hu : ((Grid.game v).toGame.anchor half).winProb U.corr = 1 := by
    rw [Game.winProb_anchor _ half (Grid.pos _).ne' U.corr_isProb]
    unfold U
    rw [QStrategy.restrict_anchorExt,h,sub_self,mul_zero,sub_zero]
  have hp : (repeated (Grid.game v) n).winProb (U.pow n).corr = 1 := by
    rw [repeated,QStrategy.corr_pow,Game.winProb_pow_prodCorr,hu,one_pow]
  let T := Carry.pull (receive W z q) (receive W z q) (codeReply W z) (codeReply W z) (U.pow n)
  have hT : (W.game z).toGame.winProb T.corr = 1 := by
    rw [← hp]
    refine (Carry.pull_prob (W.game z).toGame (repeated (Grid.game v) n) _ _ _ _
      (fun F => ?_) (fun x y a b => ?_) (U.pow n)).symm
    · rw [power_law W z hv hc hs fun x y => F (receive W z q x) (receive W z q y)]
      simp only [receive_send W z hv hc]
      rfl
    · rw [accepts_eq W z hv ha,reply_code W z ht,reply_code W z ht]
  exact ⟨_,_,T.reindex (Fintype.equivFin _) (Fintype.equivFin _),by
    rw [QStrategy.corr_reindex,hT]⟩
end Compare

end FiniteModules.Fields
