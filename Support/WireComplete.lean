import Support.WireHonest
import Support.WireSupport

/-! Assemble perfect strategies, including sampling laws with zeros. -/
noncomputable section
namespace Wire
open Gadget Joint Finset MIPStar.Connes.AltPort
variable {E L : Type} [Fintype E] (q : E → Equation L) (w : Law E)

theorem support {B : Type} (r : B → ℝ) [Fintype B] (v : Law B)
    (nn : ∀ e, 0 ≤ r e) (z : ∑ e, v.μ e * r e = 0) (e : B) (h : v.μ e ≠ 0) :
    r e = 0 := by
  have g := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun j _ => mul_nonneg (v.nn j) (nn j))).mp z
  exact (mul_eq_zero.mp (g e (mem_univ e))).resolve_left h

lemma Code.agree {P Q V R : Type} (c : Code P) (D : Read V R)
    (p : P → V) (r : c.H → V) (h : c.Holds D p r)
    (g : c.Loc → Q) (w : Q → V) (hw : ∀ j, w (g j) = Sum.elim p r j) (t : c.Ticket) :
    get D w (send g (c.lhs t)) = get D w (send g (c.rhs t)) := by
  rw [read_send D w g _ hw,read_send D w g _ hw]
  cases t with
  | inl j => exact h j
  | inr j => rfl

theorem perfect {d : ℕ} [NeZero d] (u : L → UnitaryMatrix d)
    (h : ∑ e, w.μ e * Chain.loss (q e) u = 0) :
    ∃ s : Play.State (Ask q) A (space d) (space d), s.loss (game q w) = 0 := by
  obtain ⟨p,hp⟩ := shared u
  have sel (e : E) : ∃ r : (patch q e).H → M d,
      w.μ e ≠ 0 → (patch q e).Holds Play.PVM.obs (p ∘ route (q e)) r := by
    by_cases a : w.μ e = 0
    · exact ⟨fun _ => p root,fun ne => (ne a).elim⟩
    have z := support _ w (fun j => Chain.loss_nn (q j) u) h e a
    obtain ⟨r,hr⟩ := hp (q e) z (Nat.pos_of_ne_zero (NeZero.ne d))
    exact ⟨r,fun _ => hr⟩
  choose r hr using sel
  let W : Ask q → M d := Sum.elim p (fun t => r t.1 t.2)
  refine Play.active_povm (game q w) W ?_
  intro t ht
  have act : w.μ t.1 ≠ 0 := by
    intro z
    apply ht
    show weight q w t = 0
    rw [weight,z,zero_div]
  exact (patch q t.1).agree Play.PVM.obs (p ∘ route (q t.1)) (r t.1) (hr _ act)
    (wire q t.1) W (by rintro (j|j) <;> rfl) t.2

end Wire
