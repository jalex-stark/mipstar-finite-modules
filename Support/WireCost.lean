import Support.WireRead
import Support.CanonBinary

/-! Each template comparison and each local question has one ticket.
An extra ticket compares a question with itself. This ensures that even
unused slots have a well-defined good context in the zero-loss limit. -/
noncomputable section
namespace Wire
open Filter Finset Joint Gadget MIPStar.Connes.AltPort
open scoped Topology
structure Row (d : ℕ) where
  W : Wire.Bit → UnitaryMatrix d
  b : ℝ
  pos : 0 ≤ b
  herm : ∀ a, (W a).val.IsHermitian
  law : ∀ p, Play.Law p → rectHSNorm d (Slice.eval W p)^2 ≤ Slice.fee (fun _ => 1) p ^ 2 * b

variable {P Q L : Type} {d : ℕ}
def err (r : Q → Row d) (x y : Pin Q) :=
  (Sec7.matrixTrace (Fin d)).Q (((r x.1).W x.2).val - ((r y.1).W y.2).val)

def charge (r : Q → Row d) (x y : Pin Q) := (r x.1).b + (r y.1).b + err r x y
theorem charge_nn (r : Q → Row d) (x y : Pin Q) : 0 ≤ charge r x y :=
  add_nonneg (add_nonneg (r _).pos (r _).pos) ((Sec7.matrixTrace _).nn _)

namespace Code
variable (C : Code P)
abbrev Loc := P ⊕ C.H
abbrev Ticket := C.E ⊕ C.Loc
def lhs : C.Ticket → Pin C.Loc := Sum.elim C.l (fun p => (p,a))
def rhs : C.Ticket → Pin C.Loc := Sum.elim C.r (fun p => (p,a))

variable [Fintype P] (r : C.Loc → Row d)
def sum := ∑ t : C.Ticket, charge r (C.lhs t) (C.rhs t)
def cost := C.sum r / Fintype.card C.Ticket

lemma nn : 0 ≤ C.cost r :=
  div_nonneg (sum_nonneg fun _ _ => charge_nn _ _ _) (Nat.cast_nonneg _)

lemma control (t : C.Ticket) :
    charge r (C.lhs t) (C.rhs t) ≤ C.cost r * (Fintype.card C.Ticket : ℝ) := by
  letI : Nonempty C.Ticket := ⟨t⟩
  rw [cost,div_mul_cancel₀ _ (by positivity)]
  exact single_le_sum (f:=fun i => charge r (C.lhs i) (C.rhs i))
    (fun _ _ => charge_nn _ _ _) (mem_univ t)

lemma fee_le (x : C.Loc) : (r x).b ≤ C.cost r * (Fintype.card C.Ticket : ℝ) := by
  refine le_trans ?_ (C.control r (.inr x))
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (r x).pos) ((Sec7.matrixTrace _).nn _)

lemma err_le (e : C.E) : err r (C.l e) (C.r e) ≤ C.cost r * (Fintype.card C.Ticket : ℝ) := by
  refine le_trans ?_ (C.control r (.inl e))
  exact le_add_of_nonneg_left (add_nonneg (r _).pos (r _).pos)

variable {δ k : ℕ → ℕ} (s : ∀ i, C.Loc → Row (δ i))
  (low : Sec7.Smooth.Rapid atTop k (fun i => C.cost (s i)))

def ctx (low : Sec7.Smooth.Rapid atTop k (fun i => C.cost (s i))) (j : C.Loc) :
    Ctx (atTop,k) δ where
  U i := (s i j).W
  b i := (s i j).b
  herm i := (s i j).herm
  law i := (s i j).law
  vanishes := Sec7.Smooth.rapid_squeeze (fun i => (s i j).pos) (fun i => C.fee_le (s i) j)
    (low.mul_const (Fintype.card C.Ticket : ℝ))

theorem pass_limit : C.Pass view (fun p => C.ctx s low (.inl p)) := by
  refine ⟨fun h => C.ctx s low (.inr h),fun e => ?_⟩
  have eqv : Sum.elim (fun p => C.ctx s low (.inl p)) (fun h => C.ctx s low (.inr h)) =
      C.ctx s low := by funext x; cases x <;> rfl
  rw [eqv]
  apply (Vanish.eq _ _).mpr
  have conv : Sec7.Smooth.Rapid atTop k (fun i => err (s i) (C.l e) (C.r e)) :=
    Sec7.Smooth.rapid_squeeze (fun _ => (Sec7.matrixTrace _).nn _) (fun i => C.err_le (s i) e)
      (low.mul_const (Fintype.card C.Ticket : ℝ))
  exact Vanish.small_bound conv (fun _ => le_of_eq (Slice.normalized _))

end Code
end Wire
