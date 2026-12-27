import Support.HonestAtoms

/-! A fresh triple can be assembled with private questions, then
compared to the public labels on the three specified edges. -/
noncomputable section
namespace Honest
open Play Gadget Wire Wire.Code
variable {P n : Type} [Fintype n] [DecidableEq n] (p : P → PVM Joint.A n)

omit [Fintype n] [DecidableEq n] in
theorem torsion (x : Mat n) (h : x = -x) : x = 0 := by
  apply Joint.cancel
  rw [add_eq_zero_iff_eq_neg.mpr h,add_zero]

structure Root (o : P) (c : Coordinates (Mat n)) : Prop where
  axis : ∀ t, (p o).obs (Vanish.Context.axis Prod.fst t) = c.Z t
  pair : ∀ i j, i ≠ j → (p o).obs (Vanish.Context.pair Prod.fst i j) =
    1 - ((c.p i+c.p j)+(c.p i+c.p j))

variable {o : P} {c : Coordinates (Mat n)} {X : Site → Mat n}
   {i j k : Site} {w : Bool}

lemma Root.extend {p : P → PVM Joint.A n} (e : Root p o c)
    {T : Type} (q : T → PVM Joint.A n) : Root (Sum.elim p q) (.inl o) c :=
  ⟨e.axis,e.pair⟩

theorem edge (e : Root p o c) (h : c.Common X)
    (x y : Pin P) (ij : i ≠ j)
    (hx : c.MatchTest (i+j) (get PVM.obs p x))
    (hy : c.MatchTest (i+j) (get PVM.obs p y))
    (eq : (c.p i+c.p j) * get PVM.obs p x = (c.p i+c.p j) * get PVM.obs p y) :
    (Wire.equalOn (mask o i j) x y).Pass PVM.obs p := by
  let f := c.frame torsion h
  exact equalOn p _ x y _ (e.pair i j ij)
    (f.commute_edge (c.matching torsion h hx))
    (f.commute_edge (c.matching torsion h hy)) eq

theorem triangle (e : Root p o c) (h : c.Common X) (x y z : Pin P)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (hx : c.MatchTest (i+j) (get PVM.obs p x))
    (hy : c.MatchTest (j+k) (get PVM.obs p y))
    (hz : c.MatchTest (i+k) (get PVM.obs p z))
    (tri : c.Triangle w i j k (get PVM.obs p x) (get PVM.obs p y) (get PVM.obs p z)) :
    (Wire.triangle o w i j k x y z).Pass PVM.obs p := by
  obtain ⟨A,B,C,ma,mb,mc,line,ea,eb,ec⟩ := tri
  obtain ⟨a,ha⟩ := Joint.single ma.1
  obtain ⟨b,hb⟩ := Joint.single mb.1
  obtain ⟨g,hg⟩ := Joint.single mc.1
  let q : Fin 3 → PVM Joint.A n := ![a,b,g]
  let r := Sum.elim p q
  have e0 : get PVM.obs r (aux3 0) = A := ha
  have e1 : get PVM.obs r (aux3 1) = B := hb
  have e2 : get PVM.obs r (aux3 2) = C := hg
  have h0 : c.MatchTest (i+j) (get PVM.obs r (aux3 0)) := e0.symm ▸ ma
  have h1 : c.MatchTest (j+k) (get PVM.obs r (aux3 1)) := e1.symm ▸ mb
  have h2 : c.MatchTest (i+k) (get PVM.obs r (aux3 2)) := e2.symm ▸ mc
  have f := e.extend q
  rw [Wire.triangle,pass_hide]
  refine ⟨q,?_⟩
  simp only [pass_both]
  refine ⟨matchAt r f.axis _ _ h0,matchAt r f.axis _ _ h1,matchAt r f.axis _ _ h2,
    three r _ _ _ _ ?_,edge r f h _ (outer x) ij h0 hx ?_,
    edge r f h _ (outer y) jk h1 hy ?_,edge r f h _ (outer z) ik h2 hz ?_⟩
  · rwa [e0,e1,e2]
  · rwa [e0]
  · rwa [e1]
  · rwa [e2]

end Honest
