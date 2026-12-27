import Support.JointBits

/-! Joint spectral projections for two commuting sign matrices. -/
noncomputable section
namespace Joint
open Gadget Play Finset
variable {n : Type} [Fintype n] [DecidableEq n] {X Y : Mat n}

omit [Fintype n] [DecidableEq n] in
theorem cancel {P Q : Mat n} (h : P+P = Q+Q) : P = Q := by
  rw [← two_smul ℂ,← two_smul ℂ] at h
  have e := congrArg (fun t : Mat n => (2:ℂ)⁻¹ • t) h
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using e

def piece (X : Mat n) (i : Bit) := (2:ℂ)⁻¹ • (1 + pol i X)

lemma twice (X : Mat n) (i : Bit) : piece X i + piece X i = 1 + pol i X := by
  rw [piece,← add_smul,show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

lemma piece_sa (hx : Obs X) (i : Bit) : star (piece X i) = piece X i := by
  apply cancel
  rw [← star_add,twice,star_add,star_one]
  unfold pol
  split <;> simp [hx.sa]

lemma eigen (hx : Obs X) (i : Bit) : X * piece X i = pol i (piece X i) := by
  apply cancel
  rw [← mul_add,twice,mul_add,mul_one,mul_pol,hx.sq]
  rcases binary i with rfl|rfl <;> simp [pol,← neg_add,twice]
  abel

lemma piece_same (hx : Obs X) (i : Bit) : piece X i * piece X i = piece X i := by
  apply cancel
  rw [← add_mul,twice,add_mul,one_mul,pol_mul,eigen hx]
  unfold pol
  rcases binary i with rfl|rfl <;> simp [twice,pol]

lemma piece_diff (hx : Obs X) {i j : Bit} (h : i ≠ j) : piece X i * piece X j = 0 := by
  apply cancel
  rw [← add_mul,twice,add_mul,one_mul,pol_mul,eigen hx]
  rcases binary i with rfl|rfl <;> rcases binary j with rfl|rfl <;> simp [pol] at h ⊢

lemma piece_comm (h : Commute X Y) (i : Bit) : Commute X (piece Y i) := by
  apply cancel
  rw [← mul_add,← add_mul,twice,add_mul,mul_add,one_mul,mul_one,pol_mul,mul_pol,h.eq]

lemma pieces_comm (h : Commute X Y) (i j : Bit) : Commute (piece X i) (piece Y j) :=
  (piece_comm (piece_comm h j).symm i).symm

lemma piece_full (X : Mat n) : ∑ i, piece X i = 1 := by
  have u : (univ : Finset Bit) = {0,1} := by
    ext i
    simpa only [mem_univ,mem_insert,mem_singleton,true_iff] using binary i
  rw [u,sum_pair (by decide : (0:Bit) ≠ 1)]
  apply cancel
  rw [add_add_add_comm,twice,twice]
  simp [pol]
  abel

def joint (X Y : Mat n) (i : Site) : Mat n := piece X i.1 * piece Y i.2

lemma joint_mul (h : Commute X Y) (i j : Site) :
    joint X Y i * joint X Y j =
      (piece X i.1 * piece X j.1) * (piece Y i.2 * piece Y j.2) := by
  rw [joint,joint,mul_assoc,← mul_assoc (piece Y i.2),
    (pieces_comm h.symm _ _).eq,mul_assoc (piece X j.1),← mul_assoc]

def coords (hx : Obs X) (hy : Obs Y) (h : Commute X Y) :
    Coordinates (Mat n) where
  p := joint X Y
  Z t := if t then Y else X
  sa i := by
    rw [joint,star_mul,piece_sa hx,piece_sa hy,(pieces_comm h _ _).eq]
  idemp i := by rw [joint_mul h,piece_same hx,piece_same hy]; rfl
  orth i j ne := by
    rw [joint_mul h]
    by_cases e : i.1 = j.1
    · rw [piece_diff hy (fun w => ne (Prod.ext e w)),mul_zero]
    · rw [piece_diff hx e,zero_mul]
  total := by
    rw [Fintype.sum_prod_type]
    simp only [joint,← mul_sum,piece_full,mul_one]
  obs t := by cases t; exact hx; exact hy
  eigen t i := by
    cases t
    · change X * (piece X i.1 * piece Y i.2) = pol i.1 _
      rw [← mul_assoc,eigen hx,pol_mul]
      rfl
    · change Y * (piece X i.1 * piece Y i.2) = pol i.2 _
      rw [← mul_assoc,(piece_comm h.symm _).eq,mul_assoc,eigen hy,mul_pol]
      rfl

end Joint
