import FiniteModules.Carry
import LeanMipstar.Language.Law

/-! Fixed-width fields inside binary words, and the exact law of a word with
its unused fields erased. -/
noncomputable section
namespace FiniteModules.Fields
open MIPStar MIPStar.Tables Finset
open MIPStar.Machine (bitsVal)

/-- The `m` letters starting at position `k`. -/
def fld (k m : ℕ) (w : List Bool) : List Bool := (w.drop k).take m

lemma fld_take {k m L : ℕ} (h : k+m ≤ L) (w : List Bool) : fld k m (w.take L) = fld k m w := by
  rw [fld,fld,List.drop_take,List.take_take,min_eq_left (by omega)]

lemma fld_length (k m : ℕ) (w : List Bool) : (fld k m w).length ≤ m := by
  simp [fld]

/-- Least significant digit first, in a fixed width. -/
def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | q+1, i => i.bodd :: digits q i.div2

lemma digits_length (q i : ℕ) : (digits q i).length = q := by
  induction q generalizing i with
  | zero => rfl
  | succ q ih => simp [digits,ih]

lemma val_digits (q i : ℕ) (h : i < 2^q) : bitsVal (digits q i) = i := by
  induction q generalizing i with
  | zero => simp at h; subst h; rfl
  | succ q ih =>
    rw [digits,Machine.natPoly_bitsVal_cons,ih]
    · have := Nat.bodd_add_div2 i; omega
    · rw [Nat.div2_val]; rw [pow_succ] at h; omega

lemma digits_val (w : List Bool) : digits w.length (bitsVal w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have e : bitsVal (b::w) = Nat.bit b (bitsVal w) := rfl
    rw [List.length_cons,digits,e,Nat.bodd_bit,Nat.div2_bit,ih]

section Sums
def total (s : ℕ) (f : List Bool → ℝ) : ℝ := ((words s).map f).sum

lemma total_succ (s : ℕ) (f : List Bool → ℝ) :
    total (s+1) f = total s (fun w => f (false::w)) + total s (fun w => f (true::w)) := by
  simp [total,words,List.map_map,Function.comp_def]

lemma total_add (a b : ℕ) (f : List Bool → ℝ) :
    total (a+b) f = total a fun u => total b fun v => f (u++v) := by
  induction a generalizing f with
  | zero => simp [total,words]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega,total_succ,total_succ,ih,ih]
    rfl

lemma total_congr {s : ℕ} {f g : List Bool → ℝ} (h : ∀ w, w.length = s → f w = g w) :
    total s f = total s g := by
  unfold total
  congr 1
  exact List.map_congr_left fun w hw => h w ((mem_words s w).mp hw)

lemma total_sum {X : Type} (t : Finset X) (s : ℕ) (f : X → List Bool → ℝ) :
    total s (fun w => ∑ x ∈ t, f x w) = ∑ x ∈ t, total s (f x) := by
  induction s generalizing f with
  | zero => simp [total,words]
  | succ s ih => simp only [total_succ,ih,sum_add_distrib]

lemma total_mul (s : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    total s (fun w => c * f w) = c * total s f := by
  induction s generalizing f with
  | zero => simp [total,words]
  | succ s ih => simp only [total_succ,ih,mul_add]

lemma total_const (s : ℕ) (c : ℝ) : total s (fun _ => c) = 2^s * c := by
  induction s with
  | zero => simp [total,words]
  | succ s ih => rw [total_succ,ih,pow_succ]; ring

lemma total_digits (q : ℕ) (f : List Bool → ℝ) :
    total q f = ∑ i : Fin (2^q), f (digits q i) := by
  have h : total q f = ∑ w ∈ (words q).toFinset, f w := by
    rw [List.sum_toFinset _ (nodup_words q)]; rfl
  rw [h]
  symm
  refine sum_bij' (fun i _ => digits q i.val) (fun w hw => ⟨bitsVal w,by
      rw [List.mem_toFinset,mem_words] at hw
      exact hw ▸ Machine.natPoly_bitsVal_lt w⟩) ?_ ?_ ?_ ?_ ?_
  · intro i _; rw [List.mem_toFinset,mem_words,digits_length]
  · intro w _; exact mem_univ _
  · intro i _; exact Fin.ext (val_digits q i i.isLt)
  · intro w hw
    rw [List.mem_toFinset,mem_words] at hw
    subst hw
    exact digits_val w
  · intro i _; rfl
end Sums

section Code
variable {X : Type} {m : ℕ} (e : X → List Bool) (he : ∀ x, (e x).length = m)

/-- Write several fields in order. -/
def code : (n : ℕ) → (Fin n → X) → List Bool
  | 0, _ => []
  | n+1, x => e (x 0) ++ code n (fun i => x i.succ)

include he in
lemma code_length (n : ℕ) (x : Fin n → X) : (code e n x).length = n*m := by
  induction n with
  | zero => simp [code]
  | succ n ih => rw [code,List.length_append,he,ih,Nat.succ_mul,add_comm]

include he in
lemma code_fld (n : ℕ) (x : Fin n → X) (t : List Bool) (i : Fin n) :
    fld (i*m) m (code e n x ++ t) = e (x i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [code,List.append_assoc]
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [fld,Fin.val_zero,Nat.zero_mul,List.drop_zero,List.take_append_of_le_length (he _).ge,
        List.take_of_length_le (he _).le]
    · have h : fld (i.succ.val*m) m (e (x 0) ++ (code e n (fun i => x i.succ) ++ t)) =
          fld (i.val*m) m (code e n (fun i => x i.succ) ++ t) := by
        rw [fld,Fin.val_succ,Nat.succ_mul,add_comm,← List.drop_drop,
          ← he (x 0),List.drop_left]
        rfl
      rw [h,ih]
end Code

section Mask
variable (q : ℕ)

/-- An unused field (first digit zero) is erased. -/
def erase (w : List Bool) : List Bool := if w.headD false then w else List.replicate (q+1) false

def mask (n : ℕ) (w : List Bool) : List Bool :=
  (List.range n).flatMap fun i => erase q (fld (i*(q+1)) (q+1) w)

/-- One anchored question as a field. -/
def ask {M : ℕ} : Option (Fin M) → List Bool
  | none => List.replicate (q+1) false
  | some i => true :: digits q i

/-- Read a field back. -/
def read (w : List Bool) : Option ℕ := if w.headD false then some (bitsVal w.tail) else none

lemma ask_length {M : ℕ} (x : Option (Fin M)) : (ask q x).length = q+1 := by
  cases x <;> simp [ask,digits_length]

lemma read_ask (x : Option (Fin (2^q))) : read (ask q x) = x.map Fin.val := by
  cases x with
  | none => simp [read,ask,List.replicate_succ]
  | some i => simp [read,ask,val_digits q i i.isLt]

lemma read_lt {w : List Bool} (h : w.length ≤ q+1) {u : ℕ} (hu : read w = some u) : u < 2^q := by
  unfold read at hu
  split at hu
  · cases hu
    refine (Machine.natPoly_bitsVal_lt _).trans_le (Nat.pow_le_pow_right (by decide) ?_)
    rw [List.length_tail]; omega
  · cases hu

lemma mask_append (n : ℕ) (u v : List Bool) (hu : u.length = q+1) :
    mask q (n+1) (u++v) = erase q u ++ mask q n v := by
  unfold mask
  rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  congr 1
  · rw [fld,Nat.zero_mul,List.drop_zero,List.take_append_of_le_length hu.ge,
      List.take_of_length_le hu.le]
  · refine List.flatMap_congr fun i _ => ?_
    have h : (u++v).drop (i.succ*(q+1)) = v.drop (i*(q+1)) := by
      rw [Nat.succ_mul,Nat.add_comm (i*(q+1)) (q+1),← List.drop_drop,← hu,List.drop_left]
    rw [fld,fld,h]

/-- Multiplicity of an anchored question among all seeds. -/
def times {M : ℕ} : Option (Fin M) → ℝ
  | none => 2^q
  | some _ => 1

lemma erase_law (f : List Bool → ℝ) :
    total (q+1) (fun w => f (erase q w)) = ∑ x : Option (Fin (2^q)), times q x * f (ask q x) := by
  rw [total_succ,Fintype.sum_option]
  simp only [erase,List.headD_cons,Bool.false_eq_true,if_false,if_true,times,ask,one_mul]
  rw [total_const,total_digits q fun w => f (true::w)]

theorem mask_law (n : ℕ) (f : List Bool → ℝ) :
    total (n*(q+1)) (fun w => f (mask q n w)) =
      ∑ x : Fin n → Option (Fin (2^q)), (∏ i, times q (x i)) * f (code (ask q) n x) := by
  induction n generalizing f with
  | zero => simp [total,words,mask,code]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm,total_add]
    have h₁ : total (q+1) (fun u => total (n*(q+1)) fun v => f (mask q (n+1) (u++v))) =
        total (q+1) (fun u => total (n*(q+1)) fun v => f (erase q u ++ mask q n v)) :=
      total_congr fun u hu => by simp only [mask_append q n u _ hu]
    rw [h₁,erase_law q fun w => total (n*(q+1)) fun v => f (w ++ mask q n v)]
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => Option (Fin (2^q))).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [ih fun w => f (ask q x ++ w),mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp [Fin.consEquiv,Fin.prod_univ_succ,code,mul_assoc]

lemma mask_length (n : ℕ) (w : List Bool) (h : n*(q+1) ≤ w.length) :
    (mask q n w).length = n*(q+1) := by
  have e (i : ℕ) (hi : i < n) : (erase q (fld (i*(q+1)) (q+1) w)).length = q+1 := by
    have : (i+1)*(q+1) ≤ n*(q+1) := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    unfold erase
    split
    · simp only [fld,List.length_take,List.length_drop]; omega
    · simp
  unfold mask
  rw [List.length_flatMap]
  rw [List.map_congr_left fun i hi => e i (List.mem_range.mp hi)]
  simp
end Mask

end FiniteModules.Fields
