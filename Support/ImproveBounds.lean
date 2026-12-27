import Support.ImproveDecode
import Support.Direct

/-!
The finite improvement and local separation from the two tail inequalities,
together with the other four conditions of FiniteClusters.Bounds.
-/
noncomputable section
open Finset Sign Sec4 Sec5.Tables Sec7.BinTransport
namespace Improve
variable {V L α C B D G : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] [Fintype L] [Nonempty L] [Fintype C] [Fintype B]
    {P : Finset α} {c : L → V → ℝ} {R : Rules V C B D G} {π : G → Equiv.Perm α}
    {J : Table V P → Table V P} {M H η A θ : ℝ}

/-- H may absorb fixed word lengths, but M is used in the contraction threshold. -/
structure Projection (c : L → V → ℝ) (R : Rules V C B D G) (π : G → Equiv.Perm α)
    (J : Table V P → Table V P) (M H η : ℝ) : Prop where
  preserves : Preserves P π
  linear : ∀ t, ∃ σ : V ≃+ V, ∀ v, R.action t v = σ v
  zero : J 0 = 0
  cost : ∀ (x : Table V P) (d r : ℝ), 0 ≤ d → 0 ≤ r →
    (∀ b, err P (push (π (R.stab b)) (x.bit R.first)) (x.bit R.first) ≤ d) →
    err P (x.bit 0) (fun _ => false) ≤ r →
    (∀ t v, err P (push (π (R.constant t)) (x.bit v)) (x.bit (R.action t v)) ≤ r) →
    dist x (J x) ≤ M*d + H*r + η
  zeroErr : ∀ x, err P ((J x).bit 0) (fun _ => false) ≤ η
  constantErr : ∀ x t v, err P (push (π (R.constant t)) ((J x).bit v))
    ((J x).bit (R.action t v)) ≤ η
  kernelErr : ∀ x b, ∃ t, c t R.first = 1 ∧ ∀ v, c t v = 1 →
    err P (push (π (R.stab b)) ((J x).bit v)) ((J x).bit v) ≤ η

structure Tails (J : Table V P → Table V P) (A θ : ℝ) : Prop where
  add : ∀ x, eps (J x) ≤ 1/64 → bad (J x) ≤ A*eps (J x) + θ
  dif : ∀ x y, rho (J x) (J y) ≤ 1/64 →
    avg P (fun i => if 1/16 ≤ Decode.dist (row (J x) i) (row (J y) i) then 1 else 0)
      ≤ A*rho (J x) (J y) + θ

def offset (N M H η θ : ℝ) := M*(2*θ + N*η) + H*(N*η) + η
def slack (N M H η θ : ℝ) := 3*offset N M H η θ + 4*η + 2*θ
def factor (N M H : ℝ) := 1 + 3*(M+H) + N + N^2

omit [Fintype α] [DecidableEq α] [DecidableEq V] [Fintype L] [Nonempty L] in
theorem entrance (p : Projection c R π J M H η) (x : Table V P) :
    dist x (J x) ≤ (M+H) * defect R π x + η := by
  rw [add_mul]
  exact p.cost x _ _ (defect_nn R π x) (defect_nn R π x)
    (fun b => test_le R π x (.inr (.inr (.inr b))))
    (test_le R π x (.inl ()))
    (fun t v => test_le R π x (.inr (.inr (.inl (t,v)))))

omit [DecidableEq V] [Fintype L] [Nonempty L] in
theorem departure (p : Projection c R π J M H η) (hn : 0 ≤ η) (x : Table V P) :
    defect R π (J x) ≤ size V ^ 2 * eps (J x) + η := by
  have hp := mul_nonneg (sq_nonneg (size V)) (eps_nn (J x))
  apply defect_le
  rintro (_|⟨v,w⟩|⟨t,v⟩|b)
  · exact (p.zeroErr x).trans (le_add_of_nonneg_left hp)
  · exact (loss_bound (J x) v w).trans (le_add_of_nonneg_right hn)
  · exact (p.constantErr x t v).trans (le_add_of_nonneg_left hp)
  · obtain ⟨t,ht,hm⟩ := p.kernelErr x b
    exact (hm _ ht).trans (le_add_of_nonneg_left hp)

omit [Fintype C] [Fintype B] in
theorem separate (hc : Decode.Characters c) (tail : Tails J A θ) (ha : A ≤ 1/2)
    (x y : Table V P) (hd : rho (J x) (J y) ≤ 1/64) :
    rho (J x) (J y) ≤ 2 * (eps (J x) + eps (J y)) + 2*θ := by
  have aux := monotone P (fun i => row_separation hc
    (row (J x) i) (row (J y) i) (signed _ _) (signed _ _))
  rw [avg_add,avg_add] at aux
  have h := tail.dif x y hd
  have k := mul_le_mul_of_nonneg_right ha (rho_nn (J x) (J y))
  unfold rho eps at *
  linarith only [aux,h,k]

omit [Fintype C] [Fintype B] in
theorem transport (hc : Decode.Characters c) (p : Projection c R π J M H η)
    (hn : 0 ≤ η) (x : Table V P) :
    dist (decode c (J x)) (J (decode c (J x))) ≤
      M*(2*bad (J x) + size V * η) + H*(size V * η) + η := by
  have h0 := mul_nonneg (Decode.size_pos V).le hn
  have hb : 0 ≤ bad (J x) := avg_nn _ fun _ => Decode.bad_nonneg _
  refine p.cost _ _ _ (add_nonneg (by linarith only [hb]) h0) h0 ?_ ?_ ?_
  · intro b
    obtain ⟨t,ht,h⟩ := p.kernelErr x b
    exact decode_stab hc _ _ (p.preserves _) t _ ht hn h
  · rw [exact_zero hc]
    exact h0
  · intro t v
    obtain ⟨σ,hσ⟩ := p.linear t
    rw [hσ]
    exact decode_linear hc _ _ σ hn (fun w => by rw [← hσ]; exact p.constantErr x t w) v

omit [Fintype C] [Fintype B] in
theorem improve (hc : Decode.Characters c) (p : Projection c R π J M H η)
    (tail : Tails J A θ) (hm : 0 ≤ M) (hh : 0 ≤ H) (hn : 0 ≤ η) (ht : 0 ≤ θ)
    (ha : A ≤ 1/2) (hb : 6*M*A ≤ 1/2)
    (x : Table V P) (he : eps (J x) ≤ 1/64) :
    let z := J (decode c (J x))
    eps z ≤ eps (J x)/2 + slack (size V) M H η θ ∧
    rho (J x) z ≤ 4 * eps (J x) + slack (size V) M H η θ := by
  intro z
  let u := decode c (J x)
  have hN := (Decode.size_pos V).le
  have e0 := eps_nn (J x)
  have hm1 := mul_le_mul_of_nonneg_right ha e0
  have hm2 := mul_le_mul_of_nonneg_right hb e0
  have hbad := tail.add x he
  have aux : rho u z ≤ eps (J x)/6 + offset (size V) M H η θ := by
    refine (rho_mono u z).trans ((transport hc p hn x).trans ?_)
    unfold offset
    linarith only [hm2,mul_le_mul_of_nonneg_left hbad hm]
  have off : 0 ≤ offset (size V) M H η θ := by unfold offset; positivity
  constructor
  · have ez : eps u = 0 := exact_add hc _
    rw [rho_symm] at aux
    unfold slack
    linarith only [eps_lip z u,aux,ez,hn,ht]
  · have move : rho (J x) u ≤ eps (J x) + bad (J x) := decode_cost hc _
    unfold slack
    linarith only [rho_triangle (J x) u z,move,aux,off,hm1,hbad,e0,hn,ht]


/-- All six estimates on the finite image with the parameters used in Section 5. -/
theorem bounds (hc : Decode.Characters c) (p : Projection c R π J M H η)
    (tail : Tails J A θ) (hm : 0 ≤ M) (hh : 0 ≤ H) (hn : 0 ≤ η) (ht : 0 ≤ θ)
    (ha : A ≤ 1/2) (hb : 6*M*A ≤ 1/2) :
    FiniteClusters.Bounds (defect R π) (fun y : Image J => eps y.val)
      (pick J) Image.val (1/10000) (1/64)
      (factor (size V) M H) (slack (size V) M H η θ) := by
  have hN := Decode.size_pos V
  have h₂ := sq_nonneg (size V)
  have hoff : 0 ≤ offset (size V) M H η θ := by unfold offset; positivity
  have hθ : 2*θ ≤ slack (size V) M H η θ := by unfold slack; linarith
  have hη : 3*η ≤ slack (size V) M H η θ := by unfold slack; linarith
  have hK : 1 + 3*(M+H) ≤ factor (size V) M H := by unfold factor; linarith
  have hK' : size V ^ 2 ≤ factor (size V) M H := by unfold factor; linarith
  have hK'' : size V ≤ factor (size V) M H := by unfold factor; linarith
  constructor
  · intro x
    refine (entrance p x).trans (add_le_add ?_ (by linarith only [hn,hη]))
    exact mul_le_mul_of_nonneg_right (by linarith only [hm,hh,hK]) (defect_nn R π x)
  · intro x
    have hx : eps x ≤ defect R π x :=
      eps_le _ fun v w => test_le R π x (.inr (.inl (v,w)))
    have h := (rho_mono x (J x)).trans (entrance p x)
    rw [rho_symm] at h
    have hmul := mul_le_mul_of_nonneg_right hK (defect_nn R π x)
    change eps (J x) ≤ _
    linarith only [hx,h,eps_lip (J x) x,hmul,hη]
  · rintro ⟨_,x,rfl⟩
    exact (departure p hn x).trans (add_le_add
      (mul_le_mul_of_nonneg_right hK' (eps_nn _)) (by linarith only [hn,hη]))
  · intro x y
    exact ⟨rho_mono _ _, (sup_mono _ _).trans
      (mul_le_mul_of_nonneg_right hK'' (rho_nn _ _))⟩
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ _ _ h
    refine (separate hc tail ha x y h.le).trans (add_le_add ?_ hθ)
    exact mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg (eps_nn _) (eps_nn _))
  · rintro ⟨_,x,rfl⟩ he
    exact ⟨pick J (decode c (J x)), improve hc p tail hm hh hn ht ha hb x
      (he.trans (by norm_num))⟩

end Improve
