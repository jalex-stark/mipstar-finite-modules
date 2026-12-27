import FiniteModules.Repeat

/-! Primitive recursive construction of the entire repeated game table. -/
namespace FiniteModules.Effective
open Primrec MIPStar
variable {T Z : Type} [Primcodable T] [Primcodable Z]

theorem pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma listSum {f : T → List ℕ} (h : Primrec f) : Primrec (fun t => (f t).sum) := by
  refine (list_foldr (h := fun _ p => p.1 + p.2) h (const 0)
    (.mk (Primrec.comp nat_add snd))).of_eq ?_
  intro t
  induction f t <;> simp_all

lemma listProd {f : T → List ℕ} (h : Primrec f) : Primrec (fun t => (f t).prod) := by
  refine (list_foldr (h := fun _ p => p.1 * p.2) h (const 1)
    (.mk (Primrec.comp nat_mul snd))).of_eq ?_
  intro t
  induction f t <;> simp_all

lemma listAll {l : T → List Z} {p : T → Z → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec (fun t => (l t).all (p t)) := by
  refine (list_foldr (h := fun t q => p t q.1 && q.2) hl (const true)
    (.mk (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)))).of_eq ?_
  intro t
  induction l t <;> simp_all

lemma member {l : T → List Z} {z : T → Z} (hl : Primrec l) (hz : Primrec z) :
    PrimrecPred (fun t => z t ∈ l t) :=
  ((PrimrecRel.exists_mem_list Primrec.eq).comp hl hz).of_eq (by simp)

lemma enc : Primrec CGame.equivProd := Primrec.of_equiv
lemma nx : Primrec CGame.nX := (fst.comp enc).of_eq (fun _ => rfl)
lemma ny : Primrec CGame.nY := ((fst.comp snd).comp enc).of_eq (fun _ => rfl)
lemma na : Primrec CGame.nA := ((fst.comp (snd.comp snd)).comp enc).of_eq (fun _ => rfl)
lemma nb : Primrec CGame.nB := ((fst.comp (snd.comp (snd.comp snd))).comp enc).of_eq (fun _ => rfl)
lemma weights : Primrec CGame.weights :=
  ((fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp enc).of_eq (fun _ => rfl)
lemma wins : Primrec CGame.wins :=
  ((snd.comp (snd.comp (snd.comp (snd.comp snd)))).comp enc).of_eq (fun _ => rfl)

variable {g : T → CGame} {x y a b k : T → ℕ}

lemma wt (hg : Primrec g) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun t => (g t).weight (x t) (y t)) := by
  have hp : Primrec₂ (fun t (p : ℕ × ℕ × ℕ) => decide (p.1 = x t ∧ p.2.1 = y t)) := by
    apply Primrec₂.mk
    apply PrimrecPred.decide
    exact (Primrec.eq.comp (fst.comp snd) (hx.comp fst)).and
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (hy.comp fst))
  exact listSum (list_map (listFilter (weights.comp hg) hp)
    (g := fun _ p => p.2.2) (.mk (snd.comp (snd.comp snd))))

lemma expandPR : Primrec₂ expand :=
  .mk (Primrec.ite (Primrec.eq.comp snd (const 0)) (list_range.comp fst)
    (list_cons.comp (nat_sub.comp snd (const 1)) (const [])))

lemma baseWt (hg : Primrec g) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun t => baseWeight (g t) (x t) (y t)) := by
  unfold baseWeight
  apply listSum
  refine list_map (expandPR.comp (nx.comp hg) hx) (.mk ?_)
  apply listSum
  refine list_map ((expandPR.comp (ny.comp hg) hy).comp fst) (.mk ?_)
  exact wt (hg.comp (fst.comp fst)) (snd.comp fst) snd

lemma baseV (hg : Primrec g) (hx : Primrec x) (hy : Primrec y) (ha : Primrec a)
    (hb : Primrec b) : Primrec (fun t => baseWin (g t) (x t) (y t) (a t) (b t)) := by
  apply PrimrecPred.decide
  exact (Primrec.eq.comp hx (const 0)).or ((Primrec.eq.comp hy (const 0)).or
    (member (wins.comp hg) ((nat_sub.comp hx (const 1)).pair
      ((nat_sub.comp hy (const 1)).pair (ha.pair hb)))))

lemma digitPR (hx : Primrec x) (hy : Primrec y) (hk : Primrec k) :
    Primrec (fun t => digit (x t) (y t) (k t)) :=
  nat_mod.comp (nat_div.comp hy (pow.comp hx hk)) hx

lemma repeatWt : Primrec₂ repeatWeight := by
  apply Primrec₂.mk
  unfold repeatWeight
  apply listProd
  refine list_map (list_range.comp (snd.comp fst)) (.mk ?_)
  have h : Primrec (fun t : ((CGame × ℕ) × Questions) × ℕ => t.1.1.1) :=
    fst.comp (fst.comp fst)
  exact baseWt h
    (digitPR (nat_add.comp (nx.comp h) (const 1)) (fst.comp (snd.comp fst)) snd)
    (digitPR (nat_add.comp (ny.comp h) (const 1)) (snd.comp (snd.comp fst)) snd)

lemma repeatV : Primrec₂ repeatWin := by
  apply Primrec₂.mk
  unfold repeatWin
  refine listAll (list_range.comp (snd.comp fst)) (.mk ?_)
  have h : Primrec (fun t : ((CGame × ℕ) × Play) × ℕ => t.1.1.1) :=
    fst.comp (fst.comp fst)
  have q : Primrec (fun t : ((CGame × ℕ) × Play) × ℕ => t.1.2) := snd.comp fst
  exact baseV h
    (digitPR (nat_add.comp (nx.comp h) (const 1)) (fst.comp q) snd)
    (digitPR (nat_add.comp (ny.comp h) (const 1)) (fst.comp (snd.comp q)) snd)
    (digitPR (na.comp h) (fst.comp (snd.comp (snd.comp q))) snd)
    (digitPR (nb.comp h) (snd.comp (snd.comp (snd.comp q))) snd)

theorem repeat_primrec : Primrec repeatCode :=
  dense_primrec (pow.comp (nat_add.comp (nx.comp fst) (const 1)) snd)
    (pow.comp (nat_add.comp (ny.comp fst) (const 1)) snd)
    (pow.comp (na.comp fst) snd) (pow.comp (nb.comp fst) snd) repeatWt repeatV

end FiniteModules.Effective
