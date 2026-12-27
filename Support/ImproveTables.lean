import Support.ImproveRows
import Support.Sec5.Tables

/-! Distances for the actual Boolean tables of the selected Section 7 component.
The ambient vertices outside the piece have zero weight. -/
noncomputable section
open Finset Sign Sec4 Sec5.Tables Sec7.Counting
namespace Improve
variable {V α : Type} [AddCommGroup V] [Fintype V]
    [Fintype α] [DecidableEq α] {P : Finset α}

def mass (P : Finset α) (i : α) : ℝ := if i ∈ P then 1 / (P.card:ℝ) else 0

omit [Fintype α] in
lemma mass_nn (P : Finset α) (i : α) : 0 ≤ mass P i := by
  unfold mass
  split <;> positivity

def spin (b : Bool) : ℝ := if b then -1 else 1

def row (a : Table V P) (i : α) (v : V) := spin (a.bit v i)

omit [AddCommGroup V] [Fintype V] [Fintype α] [DecidableEq α] in
lemma signed (a : Table V P) (i : α) (v : V) : row a i v ^ 2 = 1 := by
  unfold row spin
  split <;> norm_num

def avg (P : Finset α) (f : α → ℝ) : ℝ := ∑ i, mass P i * f i

lemma monotone {f g : α → ℝ} (P : Finset α) (h : ∀ i, f i ≤ g i) : avg P f ≤ avg P g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (mass_nn _ _)

lemma avg_add (P : Finset α) (f g : α → ℝ) :
    avg P (fun i => f i + g i) = avg P f + avg P g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_scale (P : Finset α) (c : ℝ) (f : α → ℝ) :
    avg P (fun i => c * f i) = c * avg P f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_nn {f : α → ℝ} (P : Finset α) (h : ∀ i, 0 ≤ f i) : 0 ≤ avg P f :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (h _)

lemma avg_eq (P : Finset α) (f : α → ℝ) :
    avg P f = (∑ i ∈ P, f i) / P.card := by
  unfold avg mass
  simp only [ite_mul, zero_mul, one_div, ← sum_filter]
  rw [show univ.filter (fun i => i ∈ P) = P by ext; simp, ← mul_sum, div_eq_inv_mul]

lemma err_eq (P : Finset α) (x y : α → Bool) :
    err P x y = avg P (fun i => miss (spin (x i)) (spin (y i))) := by
  rw [avg_eq, err, Sec7.Counting.failure]
  congr 1
  exact sum_congr rfl fun i _ => by
    cases x i <;> cases y i <;> norm_num [spin,miss,charge]

def rho (a b : Table V P) := avg P fun i => Decode.dist (row a i) (row b i)
def eps (a : Table V P) := avg P fun i => Decode.e (row a i)
def loss (a : Table V P) (v w : V) :=
  err P (a.bit (v+w)) (fun i => Bool.xor (a.bit v i) (a.bit w i))

omit [AddCommGroup V] in
lemma rho_eq (a b : Table V P) :
    rho a b = (∑ v, err P (a.bit v) (b.bit v)) / size V := by
  simp only [rho, avg, Decode.dist, err_eq, ← mul_div_assoc, ← sum_div, mul_sum, row]
  rw [sum_comm]

omit [Fintype V] in
lemma loss_eq (a : Table V P) (v w : V) :
    loss a v w = avg P (fun i => errors (row a i) v w) := by
  rw [loss, err_eq]
  congr 1
  funext i
  unfold errors row
  cases a.bit v i <;> cases a.bit w i <;> cases a.bit (v+w) i <;> norm_num [spin, miss]

lemma eps_eq (a : Table V P) :
    eps a = (∑ v, ∑ w, loss a v w) / size V ^ 2 := by
  simp only [eps, avg, Decode.e, loss_eq, ← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma eps_nn (a : Table V P) : 0 ≤ eps a :=
  avg_nn _ fun _ => Decode.e_nonneg _

omit [AddCommGroup V] in
lemma rho_nn (a b : Table V P) : 0 ≤ rho a b :=
  avg_nn _ fun _ => row_nn _ _

lemma rho_mono (a b : Table V P) : rho a b ≤ dist a b := by
  rw [rho_eq, div_le_iff₀ (Decode.size_pos _)]
  refine (sum_le_sum fun v _ => coord_le a b v).trans ?_
  exact le_of_eq (by simp [size,mul_comm])

lemma sup_mono (a b : Table V P) : dist a b ≤ size V * rho a b := by
  rw [rho_eq,mul_div_cancel₀ _ (Decode.size_pos V).ne']
  apply Sec5.Tables.dist_le
  intro v
  exact single_le_sum (f := fun u => err P (a.bit u) (b.bit u))
    (fun _ _ => err_nn _ _ _) (mem_univ v)

lemma loss_bound (a : Table V P) (v w : V) : loss a v w ≤ size V ^ 2 * eps a := by
  rw [eps_eq,mul_div_cancel₀ _ (pow_pos (Decode.size_pos V) 2).ne']
  have h (u t : V) : 0 ≤ loss a u t := err_nn _ _ _
  refine (single_le_sum (f := loss a v) (fun t _ => h v t) (mem_univ w)).trans ?_
  exact single_le_sum (f := fun u => ∑ t, loss a u t)
    (fun u _ => sum_nonneg fun t _ => h u t) (mem_univ v)

lemma eps_le (a : Table V P) {t : ℝ} (h : ∀ v w, loss a v w ≤ t) : eps a ≤ t := by
  rw [eps_eq, div_le_iff₀ (pow_pos (Decode.size_pos V) 2)]
  refine (sum_le_sum fun v _ => sum_le_sum fun w _ => h v w).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,size]
  exact le_of_eq (by ring)

lemma eps_lip (a b : Table V P) : eps a ≤ eps b + 3 * rho a b := by
  refine (monotone P (fun i => error_lip (row a i) (row b i))).trans ?_
  rw [avg_add,avg_scale]
  exact le_rfl

omit [AddCommGroup V] in
lemma rho_triangle (a b c : Table V P) : rho a c ≤ rho a b + rho b c := by
  refine (monotone P (fun i => row_triangle (row a i) (row b i) (row c i))).trans ?_
  rw [avg_add]
  exact le_rfl

omit [AddCommGroup V] in
lemma rho_symm (a b : Table V P) : rho a b = rho b a := by
  unfold rho
  exact congrArg (avg P) (funext fun _ => row_symm _ _)

/-- The finite range of a chosen projection with mean instead of worst distance. -/
structure Image (J : Table V P → Table V P) where
  val : Table V P
  mem : ∃ x, J x = val

variable (J : Table V P → Table V P)

def pick (x : Table V P) : Image J := ⟨J x, x, rfl⟩

instance : Finite (Image J) :=
  Finite.of_injective Image.val (by rintro ⟨a,_⟩ ⟨b,_⟩ h; simp_all)

instance : PseudoMetricSpace (Image J) where
  dist x y := rho x.val y.val
  dist_self x := by simp [rho_eq]
  dist_comm x y := rho_symm _ _
  dist_triangle x y z := rho_triangle _ _ _

end Improve
