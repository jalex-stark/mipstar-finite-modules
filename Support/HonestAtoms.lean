import Support.JointExact
import Support.WireBoard

/-! Realizing each local comparison using genuine simultaneous
measurements on the fixed Hilbert space. -/
noncomputable section
namespace Honest
open Wire Wire.Code Play Gadget
variable {P n : Type} [Fintype n] [DecidableEq n]
  (p : P → PVM Joint.A n)

theorem sign (x : Pin P) : Obs (get PVM.obs p x) :=
  ⟨(p x.1).obs_sq _,(p x.1).adj_obs _⟩

theorem two (x y : Pin P) (h : Commute (get PVM.obs p x) (get PVM.obs p y)) :
    (Wire.two x y).Pass PVM.obs p :=
  (pass_two _ _ _ _).mpr (Joint.pair (sign p x) (sign p y) h)

theorem three (w : Bool) (x y z : Pin P)
    (h : Line w (get PVM.obs p x) (get PVM.obs p y) (get PVM.obs p z)) :
    (Wire.three w x y z).Pass PVM.obs p :=
  (pass_three _ _ _ _ _ _).mpr (Joint.line h)

theorem equalOn (s x y : Pin P) (E : Mat n)
    (hs : get PVM.obs p s = 1 - (E + E))
    (hx : Commute E (get PVM.obs p x)) (hy : Commute E (get PVM.obs p y))
    (h : E * get PVM.obs p x = E * get PVM.obs p y) :
    (Wire.equalOn s x y).Pass PVM.obs p := by
  have comm (t : Pin P) (ht : Commute E (get PVM.obs p t)) :
      Commute (get PVM.obs p s) (get PVM.obs p t) := by
    rw [hs]
    unfold Commute SemiconjBy
    rw [sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,ht.eq]
  obtain ⟨l,ls,lx⟩ := Joint.pair (sign p s) (sign p x) (comm x hx)
  obtain ⟨r,rs,ry⟩ := Joint.pair (sign p s) (sign p y) (comm y hy)
  apply (pass_equalOn _ _ _ _ _).mpr
  refine ⟨l,r,ls,lx,rs,ry,?_⟩
  rw [Joint.select l (ls.trans hs) lx,Joint.select r (rs.trans hs) ry,h]

lemma read_outer {T : Type} (t : T → PVM Joint.A n) (x : Pin P) :
    get PVM.obs (Sum.elim p t) (outer x) = get PVM.obs p x := rfl

theorem square (x y : Pin P) (h : Square (get PVM.obs p x) (get PVM.obs p y)) :
    (Wire.square x y).Pass PVM.obs p := by
  obtain ⟨B,C,U,V,R,S,T,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨b,hb⟩ := Joint.single h₁.second
  obtain ⟨c,hc⟩ := Joint.single h₂.first
  obtain ⟨u,hu⟩ := Joint.single h₁.third
  obtain ⟨v,hv⟩ := Joint.single h₂.third
  obtain ⟨r,hr⟩ := Joint.single h₃.first
  obtain ⟨s,hs⟩ := Joint.single h₃.second
  obtain ⟨t,ht⟩ := Joint.single h₃.third
  let q : Fin 7 → PVM Joint.A n := ![b,c,u,v,r,s,t]
  let a := Sum.elim p q
  have e0 : get PVM.obs a (aux7 0) = B := hb
  have e1 : get PVM.obs a (aux7 1) = C := hc
  have e2 : get PVM.obs a (aux7 2) = U := hu
  have e3 : get PVM.obs a (aux7 3) = V := hv
  have e4 : get PVM.obs a (aux7 4) = R := hr
  have e5 : get PVM.obs a (aux7 5) = S := hs
  have e6 : get PVM.obs a (aux7 6) = T := ht
  rw [Wire.square,pass_hide]
  refine ⟨q,?_⟩
  simp only [pass_both]
  refine ⟨three a _ _ _ _ ?_,three a _ _ _ _ ?_,three a _ _ _ _ ?_,
    three a _ _ _ _ ?_,three a _ _ _ _ ?_,three a _ _ _ _ ?_⟩
  · rwa [e0,e2]
  · rwa [e1,e3]
  · rwa [e4,e5,e6]
  · rwa [e1,e4]
  · rwa [e0,e5]
  · rwa [e2,e3,e6]

theorem check (k : Gadget.Bit) (x y : Pin P)
    (h : Test k (get PVM.obs p x) (get PVM.obs p y)) :
    (Wire.check k x y).Pass PVM.obs p := by
  unfold Test at h
  unfold Wire.check
  split at h
  · rw [if_pos (by assumption)]; exact two p x y h
  · rw [if_neg (by assumption)]; exact square p x y h

theorem matchAt {o : P} {c : Coordinates (Mat n)}
    (axis : ∀ t, (p o).obs (Vanish.Context.axis Prod.fst t) = c.Z t)
    (s : Site) (x : Pin P) (h : c.MatchTest s (get PVM.obs p x)) :
    (Wire.matchAt o s x).Pass PVM.obs p := by
  rw [Wire.matchAt,pass_many]
  intro t
  apply check
  change Test _ ((p o).obs _) _
  rw [axis]
  exact h.2 t

end Honest
