import Support.StabRate
import Support.ShortSelected

/-!
The bit rounding theorem on the actual finite pieces supplied by Section 7.
The spectral certificate is for the subgroup generating list inside the
ambient group algebra. No separate subgroup presentation is required.
-/
noncomputable section
open Finset Filter Topology Sec7 Sec7.Certificate Sec5 Sec5.Tables Sec5.Selected
open scoped symmDiff
namespace Stabilizer

variable {G I J ι : Type} {Λ : Type*} (q : Sample G)

def restrict (s : G) : Equiv.Perm ↥q.P where
  toFun a := ⟨q.τ s a.val,(q.keeps s a.val).mpr a.property⟩
  invFun a := ⟨(q.τ s).symm a.val, (q.keeps s _).mp (by simp)⟩
  left_inv a := Subtype.ext ((q.τ s).symm_apply_apply _)
  right_inv a := Subtype.ext ((q.τ s).apply_symm_apply _)

def inner := FreeGroup.lift (restrict q)
def ambient := FreeGroup.lift q.τ

theorem inner_val (w : FreeGroup G) (a : ↥q.P) :
    (inner q w a).val = ambient q w a.val := by
  induction w using FreeGroup.induction_on generalizing a with
  | C1 => simp
  | of s => simp only [inner,ambient,FreeGroup.lift_apply_of]; rfl
  | inv_of s _ => simp only [inner,ambient,map_inv,FreeGroup.lift_apply_of]; rfl
  | mul x y hx hy => rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hx,hy]

theorem raw_word (w : List (G ⊕ G)) :
    ambient q (Cells.raw w) = TestBridge.permWord (BinTransport.permutations q.τ) w := by
  unfold ambient
  induction w with
  | nil => rw [Cells.raw,map_one]; rfl
  | cons s w ih =>
    cases s with
    | inl g => rw [Cells.raw,map_mul,FreeGroup.lift_apply_of,ih]; rfl
    | inr g => rw [Cells.raw,map_mul,map_inv,FreeGroup.lift_apply_of,ih]; rfl

theorem failure_on_piece (b : q.α → Bool) :
    Counting.failure q.P b = Counting.failure univ (fun a : ↥q.P => b a.val) := by
  unfold Counting.failure
  rw [card_univ, Fintype.card_coe, ← sum_attach q.P, attach_eq_univ]

theorem count_eq (rel : Λ → List (G ⊕ G)) (l : Λ) :
    ((Cells.count (BinTransport.permWord (restrict q) (rel l))) : ℝ) /
      Fintype.card ↥q.P = Selected.moved q rel l := by
  rw [Selected.moved, failure_on_piece, Counting.failure_card,card_univ]
  congr 2
  unfold Cells.count
  congr 1
  ext a
  have eq : BinTransport.permWord (restrict q) (rel l) a = a ↔
      TestBridge.permWord (BinTransport.permutations q.τ) (rel l) a.val = a.val := by
    rw [← Cells.lift_raw,← raw_word, Subtype.ext_iff]
    exact iff_of_eq (congrArg (· = a.val) (inner_val q (Cells.raw (rel l)) a))
  simp [Counting.relOK,eq]

def support (b : q.α → Bool) : Finset ↥q.P :=
  univ.filter fun a => b a.val = true

def materialize (T : Finset ↥q.P) : q.α → Bool :=
  fun a => if h : a ∈ q.P then decide (⟨a,h⟩ ∈ T) else false

@[simp] theorem support_materialize (T : Finset ↥q.P) :
    support q (materialize q T) = T := by
  ext a
  simp [support, materialize]

theorem bit_distance (b c : q.α → Bool) :
    err q.P b c = (((support q b ∆ support q c).card : ℝ) / Fintype.card ↥q.P) := by
  rw [err,failure_on_piece,Counting.failure_card,card_univ]
  congr 3
  ext a
  simp only [mem_filter,mem_univ,true_and,support,mem_symmDiff]
  cases b a.val <;> cases c a.val <;> simp

theorem support_move (w : FreeGroup G) (b : q.α → Bool) :
    support q (BinTransport.push (ambient q w) b) = (support q b).image (inner q w) := by
  ext a
  have hi : ((inner q w).symm a).val = (ambient q w).symm a.val := by
    simpa only [map_inv] using inner_val q w⁻¹ a
  rw [mem_image]
  constructor
  · intro h
    refine ⟨(inner q w).symm a,?_,(inner q w).apply_symm_apply _⟩
    simpa only [support,mem_filter,mem_univ,true_and,hi,BinTransport.push] using h
  · rintro ⟨x,hx,rfl⟩
    simpa only [support,mem_filter,mem_univ,true_and,BinTransport.push,inner_val,
      Equiv.symm_apply_apply] using hx

variable [Fintype I] [Nonempty I] (u : I → FreeGroup G)

def motion (b : q.α → Bool) : ℝ :=
  worst fun i => err q.P (BinTransport.push (ambient q (u i)) b) b

theorem motion_eq (b : q.α → Bool) :
    motion q u b = moved (inner q) u (support q b) := by
  unfold motion moved
  congr 1
  funext i
  rw [bit_distance, support_move]
  rfl

def correct (κ : ℝ) (b : q.α → Bool) := materialize q (response (inner q) u κ (support q b))

theorem correct_spec (κ : ℝ) (b : q.α → Bool) :
    motion q u (correct q u κ b) ≤ rate (inner q) u κ ∧
      err q.P (correct q u κ b) b ≤ cost κ * motion q u b + rate (inner q) u κ := by
  rw [motion_eq,motion_eq,bit_distance,correct,support_materialize]
  exact response_spec (inner q) u κ (support q b)

variable [Fintype J] [Fintype Λ] (rel : Λ → List (G ⊕ G)) {f : Filter ι}
    (Q : ι → Sample G) {κ : ℝ} {z : J → MonoidAlgebra ℝ
      (PresentedGroup (Prepared.presentation rel))}

/-- The entire output family is uniformly almost invariant, on the same
pieces and with the same relator errors as Sec5.Selected.FiniteInput. -/
theorem rounding (σ : Equiv.Perm I) (hs : ∀ i, u (σ i) = (u i)⁻¹)
    (hz : SOS (Prepared.presentation rel) (lazyD u) κ z)
    (hk : 0 < κ) (hk' : κ ≤ 1)
    (hm : ∀ l, Tendsto (fun n => Selected.moved (Q n) rel l) f (𝓝 0)) :
    ∃ η : ι → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η f (𝓝 0) ∧
      ∀ n b, motion (Q n) u (correct (Q n) u κ b) ≤ η n ∧
        err (Q n).P (correct (Q n) u κ b) b ≤ cost κ * motion (Q n) u b + η n := by
  letI : ∀ n, Nonempty ↥(Q n).P := fun n =>
    ((Q n).ne).to_subtype
  refine ⟨fun n => rate (inner (Q n)) u κ, fun _ => rate_nn _ _ _, ?_,
    fun n => correct_spec (Q n) u κ⟩
  let δ := fun n => Cells.error (restrict (Q n)) rel
  have he : Tendsto (fun n => (δ n : ℝ) / Fintype.card ↥(Q n).P) f (𝓝 0) := by
    simp only [δ, Cells.error, Nat.cast_sum, sum_div, count_eq]
    simpa only [sum_const_zero] using tendsto_finset_sum univ (fun l _ => hm l)
  exact rate_zero (fun n => inner (Q n)) u σ hs hz hk hk' he
    (fun n => Cells.error_bounds (restrict (Q n)) rel)

end Stabilizer
