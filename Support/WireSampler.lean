import Support.WireUniform
/-! Sample an equation and then a uniform ticket from its template.
Only the two routed question names are sent. -/
noncomputable section
namespace Wire
open Gadget Joint Finset MIPStar.Connes.AltPort
structure Law (E : Type) [Fintype E] where
  μ : E → ℝ
  nn : ∀ e, 0 ≤ μ e
  total : ∑ e, μ e = 1

variable {E L : Type} (q : E → Equation L)
abbrev patch (e : E) := test (shape (q e))
abbrev Ask := Port (Option L) ⊕ (Σ e, (patch q e).H)
abbrev Draw := Σ e, (patch q e).Ticket

def wire (e : E) : (patch q e).Loc → Ask q :=
  Sum.map (route (q e)) (fun h => ⟨e,h⟩)

def left (t : Draw q) := send (wire q t.1) ((patch q t.1).lhs t.2)
def right (t : Draw q) := send (wire q t.1) ((patch q t.1).rhs t.2)

lemma hasTicket (e : E) : 0 < (Fintype.card (patch q e).Ticket : ℝ) := by
  letI : Nonempty (patch q e).Ticket := ⟨.inr (.inl root)⟩
  positivity

variable [Fintype E] (w : Law E)
def weight (t : Draw q) := w.μ t.1 / (Fintype.card (patch q t.1).Ticket : ℝ)

theorem total : ∑ t, weight q w t = 1 := by
  rw [Fintype.sum_sigma]
  refine Eq.trans (sum_congr rfl (fun e _ => ?_)) w.total
  simp only [weight,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (hasTicket q e).ne'

def game : Play.Game (Ask q) A (Draw q) where
  l := left q
  r := right q
  μ := weight q w
  nn t := div_nonneg (w.nn _) (hasTicket q t.1).le
  total := total q w

variable {d : ℕ} (r : Ask q → Row d)
def bill (e : E) := (patch q e).cost (r ∘ wire q e)

theorem collect :
    Play.tracialLoss (game q w) (fun i => (r i.1).W i.2) (fun p => (r p).b) =
      ∑ e, w.μ e * bill q r e := by
  change (∑ t, weight q w t * charge r (left q t) (right q t)) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun e _ => ?_
  let C := patch q e
  change (∑ t : C.Ticket, w.μ e / (Fintype.card C.Ticket : ℝ) *
      charge (r ∘ wire q e) (C.lhs t) (C.rhs t)) = w.μ e * C.cost (r ∘ wire q e)
  rw [← Finset.mul_sum,Code.cost,Code.sum,div_mul_eq_mul_div,mul_div_assoc]

def global (l : L) := rounded (r ∘ Sum.inl) (some l)

omit [Fintype E] in
theorem consistent (e : E) :
    localLoss (shape (q e)) (r ∘ wire q e) = Chain.loss (q e) (global q r) :=
  loss_plug (q e) (rounded (r ∘ Sum.inl))

end Wire
