import Support.HonestTriangle

/-! Completeness of the finite comparison board. Its public
measurements are supplied in advance. Only their off-diagonal
slot values are constrained, even for reversed operands. -/
noncomputable section
namespace Honest
open Play Gadget Wire Wire.Code
variable {L n : Type} [Fintype n] [DecidableEq n]
    {c : Coordinates (Mat n)} {X : Site → Mat n} {U U' : L → Site → Site → Mat n}
    {i j : Site}

lemma translated (h : c.Common X) (ij : i ≠ j) : c.MatchTest (i+j) (X (i+j)) := by
  apply h.matchAt
  intro e
  exact ij ((Gadget.back i j).symm.trans (by rw [e,zero_add]))

lemma term (h : c.Common X) (u : ∀ l, c.Label X (U l)) (ij : i ≠ j)
    (a : Term L) : c.MatchTest (i+j) (Term.edge X U i j a) := by
  cases a with
  | id => exact translated h ij
  | label l => exact (u l).atEdge i j ij
  | inv l =>
    rw [add_comm i j]
    exact (u l).atEdge j i ij.symm

omit [Fintype n] [DecidableEq n] in
lemma replace_edge (hu : ∀ l i j, i ≠ j → U' l i j = U l i j)
    (a : Term L) (ij : i ≠ j) : Term.edge X U' i j a = Term.edge X U i j a := by
  cases a with
  | id => rfl
  | label l => exact hu l i j ij
  | inv l => exact hu l j i ij.symm

lemma replace_slots {E : Type} {q : E → Equation L} (h : Checks q c X U)
    (hu : ∀ l i j, i ≠ j → U' l i j = U l i j) : Checks q c X U' := by
  refine ⟨h.common,?_,?_⟩
  · intro l
    have hl := h.labels l
    constructor
    · intro i j ij
      rw [hu _ _ _ ij]
      exact hl.atEdge i j ij
    · intro i j k ij jk ik
      rw [hu _ _ _ ij,hu _ _ _ ik]
      exact hl.right i j k ij jk ik
    · intro i j k ij jk ik
      rw [hu _ _ _ jk,hu _ _ _ ik]
      exact hl.left i j k ij jk ik
  · intro e
    rw [replace_edge hu _ (by decide : (0:Site) ≠ east),
      replace_edge hu _ (by decide : east ≠ north),
      replace_edge hu _ (by decide : (0:Site) ≠ north)]
    exact h.tests e

variable (p : Port L → PVM Joint.A n)

theorem common (e : Root p root c) (h : c.Common (Wire.X PVM.obs p)) :
    Wire.common.Pass PVM.obs p := by
  rw [Wire.common,pass_both,pass_both,pass_link,pass_many]
  exact ⟨h.zero.trans (p root).obs_const.symm,three p _ _ _ _ h.triple,
    fun s => matchAt p e.axis _ _ (h.matchAt _ s.property)⟩

theorem store (e : Root p root c) (h : c.Common (Wire.X PVM.obs p))
    (l : L) (u : c.Label (Wire.X PVM.obs p) (Wire.U PVM.obs p l)) :
    (Wire.store l).Pass PVM.obs p := by
  rw [Wire.store,pass_both,pass_many,pass_many]
  refine ⟨fun s => matchAt p e.axis _ _ (u.atEdge _ _ s.property),?_⟩
  rintro ⟨⟨i,j,k⟩,ij,jk,ik⟩
  rw [Wire.moves,pass_both]
  exact ⟨triangle p e h _ _ _ ij jk ik (u.atEdge _ _ ij) (translated h jk)
    (u.atEdge _ _ ik) (u.right _ _ _ ij jk ik),
    triangle p e h _ _ _ ij jk ik (translated h ij) (u.atEdge _ _ jk)
    (u.atEdge _ _ ik) (u.left _ _ _ ij jk ik)⟩

theorem equation (e : Root p root c) (q : Equation L)
    (h : Checks (fun _ : Unit => q) c (Wire.X PVM.obs p) (Wire.U PVM.obs p)) :
    (Wire.triangle root q.neg 0 east north (Wire.edge 0 east q.x)
      (Wire.edge east north q.y) (Wire.edge 0 north q.z)).Pass PVM.obs p := by
  have ij : (0:Site) ≠ east := by decide
  have jk : east ≠ north := by decide
  have ik : (0:Site) ≠ north := by decide
  apply triangle p e h.common _ _ _ ij jk ik
  · rw [read_edge]
    exact term h.common h.labels ij q.x
  · rw [read_edge]
    exact term h.common h.labels jk q.y
  · rw [read_edge]
    exact term h.common h.labels ik q.z
  · rw [read_edge,read_edge,read_edge]
    exact h.tests ()

theorem board [Fintype L] (q : Equation L)
    (h : Checks (fun _ : Unit => q) c X U)
    (p : Port L → PVM Joint.A n)
    (ha : (p root).obs Joint.a = c.Z false)
    (hb : (p root).obs Joint.b = c.Z true)
    (hm : ∀ i j, i ≠ j → (p root).obs (Vanish.Context.pair Prod.fst i j) =
      1 - ((c.p i+c.p j)+(c.p i+c.p j)))
    (hx : Wire.X PVM.obs p = X)
    (hu : ∀ l i j, i ≠ j → Wire.U PVM.obs p l i j = U l i j) :
    (Wire.board q).Pass PVM.obs p := by
  have e : Root p root c := ⟨fun t => by cases t; exact ha; exact hb,hm⟩
  have g : Checks (fun _ : Unit => q) c (Wire.X PVM.obs p) (Wire.U PVM.obs p) := by
    rw [hx]
    exact replace_slots h hu
  rw [Wire.board,pass_both,pass_both,pass_many]
  exact ⟨common p e g.common,fun l => store p e g.common l (g.labels l),equation p e q g⟩

end Honest
