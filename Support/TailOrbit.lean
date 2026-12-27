import Support.TailModes

/-! The contragredient action on binary character labels. -/
noncomputable section
open Finset Sec4.Characters Sec5.Tables Sec5.Selected Sec7.BinTransport
namespace RankTail
variable {m : ℕ} {G : Type} {q : Sample G}

def transv (i j : Fin m) (v : V m) : V m :=
  v + fun k => if i = k then v j else 0

theorem transv_apply (i j k : Fin m) (v : V m) :
    transv i j v k = if i = k then v k + v j else v k := by
  by_cases h : i = k <;> simp [transv,h]

theorem transv_inv (i j : Fin m) (ij : i ≠ j) (v : V m) :
    transv i j (transv i j v) = v := by
  funext k
  by_cases h : i = k
  · subst k
    simp only [transv_apply, if_neg ij]
    exact (by decide : ∀ a b : ZMod 2, a + b + b = a) _ _
  · simp only [transv_apply, if_neg h]

def tr (i j : Fin m) (ij : i ≠ j) : V m ≃+ V m where
  toFun := transv i j
  invFun := transv i j
  left_inv := transv_inv i j ij
  right_inv := transv_inv i j ij
  map_add' := by
    intro x y
    funext k
    simp only [transv_apply, Pi.add_apply]
    split <;> ring

theorem transv_dot (i j : Fin m) (u x : V m) :
    dot u (transv i j x) = dot u x + u i * x j := by
  rw [transv, dot_add]
  simp [dot, mul_ite]

theorem dual (i j : Fin m) (ij : i ≠ j) (u x : V m) :
    chi u x = chi (transv i j u) (transv j i x) := by
  unfold chi
  rw [dot_comm (transv i j u),transv_dot,transv_apply, if_neg ij.symm,
    dot_comm (transv j i x),transv_dot]
  congr 1
  rw [mul_comm (x i)]
  exact (by decide : ∀ a b : ZMod 2, a = a + b + b) _ _

abbrev Fam (q : Sample G) (m : ℕ) := Table (V m) q.P

/-- Transport all tests in a family, with the stated error budget. -/
def Carry (q : Sample G) (A : Fam q m → Prop) (t u : V m) (d : ℝ) : Prop :=
  ∃ (T : V m ≃+ V m) (π : Equiv.Perm q.α),
    (∀ x, π x ∈ q.P ↔ x ∈ q.P) ∧
    (∀ v, chi t v = chi u (T v)) ∧
    ∀ a, A a → ∀ v, Sec5.Tables.err q.P (push π (a.bit v)) (a.bit (T v)) ≤ d

def Constants (q : Sample G) (A : Fam q m → Prop) (ε : ℝ) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∃ π : Equiv.Perm q.α,
    (∀ x, π x ∈ q.P ↔ x ∈ q.P) ∧
    ∀ a, A a → ∀ v, Sec5.Tables.err q.P (push π (a.bit v)) (a.bit (transv i j v)) ≤ ε

variable {A : Fam q m → Prop} {ε d : ℝ}

lemma origin (A : Fam q m → Prop) (t : V m) : Carry q A t t 0 := by
  refine ⟨AddEquiv.refl _,Equiv.refl _,fun _ => Iff.rfl,fun _ => rfl,?_⟩
  intro a _ v
  exact (err_self q.P (a.bit v)).le

lemma rotate {i j : Fin m} (ij : i ≠ j) (h : Constants q A ε) {t u : V m}
    (hc : Carry q A t u d) : Carry q A t (transv i j u) (d+ε) := by
  obtain ⟨T,σ,hσ,hT,he⟩ := hc
  obtain ⟨π,hπ,hp⟩ := h j i ij.symm
  refine ⟨T.trans (tr j i ij.symm), σ.trans π, fun x => (hπ (σ x)).trans (hσ x),
    fun v => (hT v).trans (dual _ _ ij _ _),?_⟩
  intro a ha v
  have hi : Preserves q.P (fun _ : Unit => π) := fun _ => hπ
  refine (err_triangle q.P (push π (push σ (a.bit v))) (push π (a.bit (T v)))
    (a.bit (transv j i (T v)))).trans ?_
  have eq := err_push hi () (push σ (a.bit v)) (a.bit (T v))
  exact add_le_add (eq.le.trans (he a ha v)) (hp a ha _)

end RankTail
