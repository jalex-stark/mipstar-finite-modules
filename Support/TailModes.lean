import Support.TailGeometry

/-!
Per-label approximate equivariance implies both instances of the geometry
hypothesis of the tail theorem. The error costs N times the per-label
disagreement probability for additivity, and 2N for a pair of tables.
-/
noncomputable section
open Finset Sec4.Characters Sec5.Tables Sec5.Selected Sec7.BinTransport
namespace RankTail
variable {G : Type} {q : Sample G} {m : ℕ}

/-- The shear kernel for every generator and the fixed changes of coordinates
taking it to all nontrivial characters. Only their effect on the labels and
invariance of the selected set enter here. -/
structure Coordinates (q : Sample G) (m : ℕ) where
  normal : G → V m
  basis : G → V m → V m ≃+ V m
  vertex : G → V m → Equiv.Perm q.α
  keeps : ∀ s u x, vertex s u x ∈ q.P ↔ x ∈ q.P
  acts : ∀ s u, u ≠ 0 → ∀ v, chi (normal s) v = chi u (basis s u v)

structure Moves (C : Coordinates q m) (a : Table (V m) q.P) (ε : ℝ) : Prop where
  shear : ∀ s v, chi (C.normal s) v = 1 →
    Sec5.Tables.err q.P (push (q.τ s) (a.bit v)) (a.bit v) ≤ ε
  basis : ∀ s u, u ≠ 0 → ∀ v,
    Sec5.Tables.err q.P (push (C.vertex s u) (a.bit v)) (a.bit (C.basis s u v)) ≤ ε

private lemma moved_count {α : Type} {P : Finset α} (hp : P.Nonempty)
    (σ : Equiv.Perm α) (hσ : ∀ x, σ x ∈ P ↔ x ∈ P)
    (a b : α → Bool) {ε : ℝ} (h : Sec5.Tables.err P (push σ a) b ≤ ε) :
    ((P.filter fun x => a x ≠ b (σ x)).card:ℝ) ≤ ε*P.card := by
  have eq : Sec5.Tables.err P (push σ a) b = Sec5.Tables.err P a (fun x => b (σ x)) := by
    unfold Sec5.Tables.err Sec7.Counting.failure
    conv_lhs => lhs; rw [← perm_sum σ hσ]
    simp [push]
  rw [eq, Sec5.Tables.err, Sec7.Counting.failure_card,
    div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hp))] at h
  simpa using h

/-- Raise coordinate agreement to simultaneous agreement at the price of a union bound. -/
theorem simultaneous (q : Sample G) (a : Table (V m) q.P)
    (σ : Equiv.Perm q.α) (hσ : ∀ x, σ x ∈ q.P ↔ x ∈ q.P)
    (g : V m → V m) (S : V m → Prop) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ v, S v → Sec5.Tables.err q.P (push σ (a.bit v)) (a.bit (g v)) ≤ ε) :
    Except q.P (N m * ε * q.P.card)
      (fun x => ∀ v, S v → Improve.row a x v = Improve.row a (σ x) (g v)) := by
  classical
  let T (v : V m) := if S v then q.P.filter fun x => a.bit v x ≠ a.bit (g v) (σ x) else ∅
  have small (v : V m) : ((T v).card:ℝ) ≤ ε*q.P.card := by
    by_cases hv : S v
    · simp only [T, if_pos hv]
      exact moved_count q.ne σ hσ _ _ (h v hv)
    · simp only [T, if_neg hv, card_empty, Nat.cast_zero]
      positivity
  refine ⟨univ.biUnion T, ?_, ?_⟩
  · calc
      _ ≤ ((∑ v, (T v).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _ : V m, ε*q.P.card := by
        rw [Nat.cast_sum]; exact sum_le_sum fun v _ => small v
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  · intro x hx ht v hv
    have eq : a.bit v x = a.bit (g v) (σ x) := by
      by_contra hne
      exact ht (mem_biUnion.mpr ⟨v,mem_univ _,by simp [T,hv,hx,hne]⟩)
    exact congrArg Improve.spin eq

lemma Except.map {α : Type} {P : Finset α} {c : ℝ} {R S : α → Prop}
    (h : Except P c R) (f : ∀ x, R x → S x) : Except P c S := by
  obtain ⟨T,hT,h⟩ := h
  exact ⟨T,hT,fun x hx hn => f x (h x hx hn)⟩

lemma Except.pair {α : Type} {P : Finset α} {c : ℝ} {R S : α → Prop}
    (h : Except P c R) (k : Except P c S) : Except P (2*c) (fun x => R x ∧ S x) := by
  classical
  obtain ⟨T,hT,h⟩ := h
  obtain ⟨U,hU,k⟩ := k
  refine ⟨T ∪ U, ?_, fun x hx hn =>
    ⟨h x hx (fun h => hn (mem_union_left _ h)), k x hx (fun h => hn (mem_union_right _ h))⟩⟩
  have le := Nat.cast_le (α := ℝ) |>.mpr (card_union_le T U)
  rw [Nat.cast_add] at le
  linarith only [le,hT,hU]

variable {a b : Table (V m) q.P} {ε : ℝ}
theorem shear_ok (C : Coordinates q m) (he : 0 ≤ ε) (ha : Moves C a ε) (s : G) :
    Except q.P (N m * ε * q.P.card)
      (fun x => ∀ v, chi (C.normal s) v = 1 → Improve.row a x v = Improve.row a (q.τ s x) v) :=
  simultaneous q a (q.τ s) (q.keeps s) id (fun v => chi (C.normal s) v = 1) he (ha.shear s)

theorem basis_ok (C : Coordinates q m) (he : 0 ≤ ε) (ha : Moves C a ε) (s : G)
    (u : V m) (hu : u ≠ 0) :
    Except q.P (N m * ε * q.P.card)
      (fun x => ∀ v, Improve.row a x v = Improve.row a (C.vertex s u x) (C.basis s u v)) :=
  (simultaneous q a (C.vertex s u) (C.keeps s u) (C.basis s u) (fun _ => True) he
    (fun v _ => ha.basis s u hu v)).map (fun _ h v => h v trivial)

theorem add_geometry (C : Coordinates q m) (he : 0 ≤ ε) (ha : Moves C a ε) :
    Geometry q (addF a) (N m * ε) := by
  intro s
  refine ⟨C.normal s, ?_, ?_⟩
  · refine (shear_ok C he ha s).map ?_
    intro x hx p hp hq
    have hz : chi (C.normal s) (p.1+p.2) = 1 := by rw [chi_add,hp,hq,one_mul]
    simp only [addF, Sign.errors, hx _ hp, hx _ hq, hx _ hz]
  · intro u hu
    refine ⟨C.vertex s u, (C.basis s u).toEquiv, C.keeps s u, C.acts s u hu,
      (basis_ok C he ha s u hu).map ?_⟩
    intro x hx p
    simp only [addF, Sign.errors, hx, map_add]
    rfl

theorem diff_geometry (C : Coordinates q m) (he : 0 ≤ ε)
    (ha : Moves C a ε) (hb : Moves C b ε) :
    Geometry q (diffF a b) (2*(N m * ε)) := by
  intro s
  rw [mul_assoc 2]
  refine ⟨C.normal s, ?_, ?_⟩
  · refine ((shear_ok C he ha s).pair (shear_ok C he hb s)).map ?_
    intro x hx p hp _
    simp only [diffF,hx.1 _ hp,hx.2 _ hp]
  · intro u hu
    refine ⟨C.vertex s u, (C.basis s u).toEquiv, C.keeps s u, C.acts s u hu,
      ((basis_ok C he ha s u hu).pair (basis_ok C he hb s u hu)).map ?_⟩
    intro x hx p
    simp only [diffF,hx.1,hx.2]
    rfl

end RankTail
