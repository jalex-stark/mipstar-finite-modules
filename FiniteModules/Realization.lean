import FiniteModules.Reduction
import FiniteModules.Regular
import FiniteModules.Columns
import FiniteModules.FiniteImage

/-! Exact finite solutions for every detected word on the proposed layout.
The auxiliary and ambient lists are exactly those used in the certificates. -/
noncomputable section
namespace FiniteModules.Model
open Sec4.Characters Sec5.Linearize Sec7 Sec7.TestBridge Sec7.BinTransport
open Spelling Blocks Columns LeftRegular
open Improve.Bit.Canonical (Index Letter)

variable {m l h : ℕ} {O S F R : Type} [Field F]
    {eqs : O → List S × Option (List S)}
    (a : Index m) (r : Fin h → Script m S F) (t : Fin l → List (Symbols m S))

abbrev GroupOf (m : ℕ) (R : Type) [Ring R] := Elementary.UnitMat (Blocks.Space m) R

section Matrix
variable [Ring R] [Algebra K R] [Algebra F R] (φ : Presented eqs →+* R) (w : List S)
    [Fintype (GroupOf m R)] [DecidableEq (GroupOf m R)]

def trial (F : Type) [Field F] [Algebra F R] : Trial m S (H m S F) (GroupOf m R) where
  W := rep.comp (FreeGroup.lift (U φ F m))
  u s := rep (ambient φ m s)
  J := LeftRegular.flip (Z φ w (coord a.base))

lemma word_rep {I G : Type} [Group G] [Fintype G] [DecidableEq G]
    (u : I → G) (v : I ⊕ I → Published.Mat G)
    (hv : ∀ i, v i = rep (FreeGroup.lift u (Decompose.signed I i))) (s : Text I) :
    word v s = rep (eval u s) := by
  induction s with
  | nil => rw [nil_word,empty,map_one]
  | cons i l ih =>
    rw [cons_word,ih,hv,← map_mul]
    cases i <;> simp [eval,Decompose.signed,Cells.raw]

lemma axis (i : H m S F ⊕ H m S F) : (trial a φ w F).U i = rep (U φ F m (strip i)) := by
  cases i <;> simp [Trial.U,trial,strip,Decompose.signed,axis_self]

lemma letter (s : Symbols m S) : letters (trial a φ w F).u s = rep (ambient φ m (strip s)) := by
  cases s <;> simp [letters,trial,strip,adj,ambient_self]

omit [Algebra K R] in
lemma aux_word (p : Script m S F) :
    word (trial a φ w F).U p = rep (eval (U φ F m) p) :=
  word_rep _ _ (fun _ => rfl) _

omit [Algebra K R] in
lemma ambient_word (p : List (Symbols m S)) :
    word (letters (trial a φ w F).u) p = rep (eval (ambient φ m) p) := by
  apply word_rep
  intro i
  cases i <;> simp [letters,trial,adj,Decompose.signed]

lemma sign (j : Pos w × V m) :
    (trial a φ w F).Z (layout a r t) w j = rep (Z φ j.1.val j.2) := by
  rw [Trial.Z,spelling,aux_word,Columns.evaluate]

lemma tuples (j : Kind a S) (k : Tuple.Instances (Pos w) (Occ w) j) :
    matrix ((trial a φ w F).Z (layout a r t) w) (letters (trial a φ w F).u)
        (Tuple.lhs (table a w) j) k =
      matrix ((trial a φ w F).Z (layout a r t) w) (letters (trial a φ w F).u)
        (Tuple.rhs (table a w) j) k := by
  rcases j with ⟨v,z⟩ | ⟨c,v⟩ | b | ⟨s,i⟩
  · change Pos w at k
    simp only [Tuple.lhs,Tuple.rhs,matrix,sign,Columns.add,map_mul]
  · change Pos w at k
    simp only [Tuple.lhs,Tuple.rhs,matrix,sign,letter,adj,← map_mul]
    exact congrArg rep (Columns.constant φ k.val c v)
  · change Pos w at k
    simp only [Tuple.lhs,Tuple.rhs,matrix,sign,letter,adj,← map_mul]
    exact congrArg rep (Columns.stab φ k.val b)
  · change Occ w (s,i) at k
    simp only [Tuple.lhs,Tuple.rhs,matrix,sign,letter,adj,← map_mul]
    exact congrArg rep (Columns.adjacent φ k.val.val s (a.ne i))

variable [Fintype (H m S F)]

set_option maxHeartbeats 1200000 in
theorem pass (hr : Present.Holds (U φ F m) (Prepared.presentation r))
    (ht : Present.Holds (ambient φ m) (Prepared.presentation t))
    (hw : φ (monomial eqs w) ≠ 0) : (trial a φ w F).Pass (layout a r t) w 0 := by
  refine ⟨⟨fun _ => unitary _,fun _ => unitary _,flip_unitary _⟩,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have he : (trial a φ w F).W (Cells.raw (r i)) = 1 :=
      (congrArg rep (hr _ (Set.mem_range_self i))).trans (map_one _)
    simp only [layout,he,sub_self,Tr.Q_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,le_refl]
  · intro s i
    dsimp only [layout]
    rw [letter,axis,aux_word,adj,← map_mul,← map_mul,normalized,sub_self,Tr.Q_zero]
  · intro i
    have he : eval (ambient φ m) (t i) = 1 := ht _ (Set.mem_range_self i)
    dsimp only [layout]
    rw [ambient_word,he,map_one,sub_self,Tr.Q_zero]
  · intro j
    rw [sign]
    constructor
    · simp only [cost,bracket,axis,← map_mul,central,sub_self,Tr.Q_zero,Finset.sum_const_zero,le_refl]
    · rw [← map_mul,Columns.square,map_one,sub_self,Tr.Q_zero]
  · intro j x
    have same (u v : Published.Mat (GroupOf m R)) (e : u = v) :
        (matrixTrace (GroupOf m R)).Q (u-v) ≤ 0 := by rw [e,sub_self,Tr.Q_zero]
    exact same _ _ (tuples a r t φ w j x)
  · dsimp only
    rw [sign,indexOf_eq w w (List.suffix_refl w)]
    have ha := anti _ (nonzero φ w a.base hw) (Columns.square φ w (coord a.base))
    change (matrixTrace _).Q (LeftRegular.flip (Z φ w (coord a.base)) * rep (Z φ w (coord a.base)) *
      star (LeftRegular.flip (Z φ w (coord a.base))) + rep (Z φ w (coord a.base))) ≤ 0
    rw [ha,neg_add_cancel,Tr.Q_zero]

end Matrix

theorem realize [Algebra K F] [Finite F] [Fintype S] [Fintype (H m S F)] [Finite O]
    (hm : 4 ≤ m)
    (hr : ∀ (G : Type) [Group G] (u : H m S F → G), Heis.Laws u →
      Present.Holds u (Prepared.presentation r))
    (ht : BinaryTable.Models eqs t) : Realize eqs (layout a r t) := by
  classical
  intro w hw
  obtain ⟨B,ringB,finB,binB,algB,φ,hφ⟩ := FiniteImage.extend F hw
  letI : Fintype (GroupOf m B) := Fintype.ofFinite _
  exact ⟨GroupOf m B,inferInstance,inferInstance,inferInstance,trial a φ w F,
    pass a r t φ w (hr _ _ (Blocks.laws φ)) (ambient_law φ hm ht) hφ⟩

end FiniteModules.Model
