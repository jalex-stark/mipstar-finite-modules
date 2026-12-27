import FiniteModules.Printing
import FiniteModules.SpellEval

/-! Balanced words for the middle block. A word of length `n` over the algebra
generators is spelled by at most `136 (n+1)^2` axis letters, by multiplying
neighbouring factors in rounds. -/
noncomputable section
namespace FiniteModules.Balanced
open Elementary Blocks Spelling
open Sec5.Linearize (K Presented)
open Improve.Bit.Canonical (coeff)
attribute [local simp] α β ζ last top

section Pairing
variable {X Y : Type}

def step (f : X → X → X) (x : X) : Option X × List X → Option X × List X
  | (none,o) => (some x,o)
  | (some y,o) => (none,f x y :: o)

def sweep (f : X → X → X) (l : List X) := l.foldr (step f) (none,[])
def pair (f : X → X → X) (l : List X) := (sweep f l).1.toList ++ (sweep f l).2

lemma sweep_length (f : X → X → X) (l : List X) :
    (sweep f l).1.toList.length + 2 * (sweep f l).2.length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (step f x (sweep f l)).1.toList.length + 2 * (step f x (sweep f l)).2.length = _
    rcases h : sweep f l with ⟨_|y,o⟩ <;> rw [h] at ih <;> simp [step] at ih ⊢ <;> omega

lemma pair_length (f : X → X → X) (l : List X) : (pair f l).length ≤ (l.length+1)/2 := by
  have h := sweep_length f l
  have : (sweep f l).1.toList.length ≤ 1 := by cases (sweep f l).1 <;> simp
  rw [pair,List.length_append]
  omega

lemma pair_short (f : X → X → X) (l : List X) (h : l.length ≤ 1) : pair f l = l := by
  rcases l with _|⟨x,_|⟨y,l⟩⟩
  · rfl
  · rfl
  · simp at h

/-- A relation compatible with the operation passes to products. -/
lemma pair_rel [Monoid Y] {f : X → X → X} (r : X → Y → Prop)
    (hf : ∀ x y a b, r x a → r y b → r (f x y) (a*b)) {l : List X} {v : List Y}
    (h : List.Forall₂ r l v) : ∃ v', List.Forall₂ r (pair f l) v' ∧ v'.prod = v.prod := by
  have key : ∃ (p : Option Y) (o : List Y),
      List.Forall₂ r (sweep f l).1.toList p.toList ∧ List.Forall₂ r (sweep f l).2 o ∧
        p.toList.prod * o.prod = v.prod := by
    induction h with
    | nil => exact ⟨none,[],.nil,.nil,by simp⟩
    | @cons x a l v hx _ ih =>
      obtain ⟨p,o,hp,ho,e⟩ := ih
      change ∃ p' o', List.Forall₂ r (step f x (sweep f l)).1.toList _ ∧
        List.Forall₂ r (step f x (sweep f l)).2 _ ∧ _
      rcases hs : sweep f l with ⟨_|y,o'⟩ <;> rw [hs] at hp ho
      · rcases p with _|b
        · exact ⟨some a,o,.cons hx .nil,ho,by simpa using congrArg (a * ·) e⟩
        · cases hp
      · rcases p with _|b
        · cases hp
        · cases hp with
          | cons hy _ =>
            exact ⟨none,(a*b)::o,.nil,.cons (hf _ _ _ _ hx hy) ho,by
              simpa [mul_assoc] using congrArg (a * ·) e⟩
  obtain ⟨p,o,hp,ho,e⟩ := key
  exact ⟨p.toList ++ o,List.rel_append hp ho,by rw [List.prod_append,e]⟩

lemma pair_all {f : X → X → X} {p q : X → Prop} (hpq : ∀ x, p x → q x)
    (hf : ∀ x y, p x → p y → q (f x y)) {l : List X} (h : ∀ x ∈ l, p x) :
    ∀ x ∈ pair f l, q x := by
  have key : (∀ x ∈ (sweep f l).1.toList, p x) ∧ ∀ x ∈ (sweep f l).2, q x := by
    induction l with
    | nil => simp [sweep]
    | cons x l ih =>
      have i := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hx := h x List.mem_cons_self
      change (∀ z ∈ (step f x (sweep f l)).1.toList, p z) ∧
        ∀ z ∈ (step f x (sweep f l)).2, q z
      rcases hs : sweep f l with ⟨_|y,o⟩ <;> rw [hs] at i
      · exact ⟨by simpa [step] using hx,i.2⟩
      · refine ⟨by simp [step],?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hf _ _ hx (i.1 y (by simp))
        · exact i.2 z hz
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hpq x (key.1 x hx)
  · exact key.2 x hx

def rounds (f : X → X → X) (n : ℕ) (l : List X) := (pair f)^[n] l

lemma rounds_succ (f : X → X → X) (n : ℕ) (l : List X) :
    rounds f (n+1) l = pair f (rounds f n l) := Function.iterate_succ_apply' _ _ _

lemma rounds_length (f : X → X → X) (n : ℕ) (l : List X) (h : l.length ≤ 2^n) :
    (rounds f n l).length ≤ 1 := by
  induction n generalizing l with
  | zero => simpa [rounds] using h
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply]
    apply ih
    have := pair_length f l
    rw [pow_succ] at h
    omega

lemma rounds_stable (f : X → X → X) {n k : ℕ} (hk : n ≤ k) (l : List X)
    (h : l.length ≤ 2^n) : rounds f k l = rounds f n l := by
  induction k,hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [rounds_succ,ih,pair_short f _ (rounds_length f n l h)]

end Pairing

variable {m : ℕ} {O S F R : Type} [Field F]

/-- The middle indices α, β, ζ. -/
def pt : Fin 3 → Space m
  | 0 => α
  | 1 => β
  | 2 => ζ

lemma pt_ne {i j : Fin 3} (h : i ≠ j) : (pt i : Space m) ≠ pt j := by
  fin_cases i <;> fin_cases j <;> simp_all [pt,α,β,ζ]

def third (i j : Fin 3) : Fin 3 := -(i+j)
lemma third_ne {i j : Fin 3} (h : i ≠ j) : i ≠ third i j ∧ third i j ≠ j := by
  revert i j; decide

/-- One word for every ordered pair of middle indices. -/
abbrev Cell (m : ℕ) (S F : Type) := Fin 3 → Fin 3 → Script m S F

def one' : Script m S F := single (D none,1)
def unit : Cell m S F
  | 0,1 => single (B,1)
  | 1,2 => single (C,1)
  | 2,0 => one'
  | 0,2 => comm (single (B,1)) (single (C,1))
  | 1,0 => comm (single (C,1)) one'
  | 2,1 => comm one' (single (B,1))
  | _,_ => []

def d (s : S) : Script m S F := single (D (some s),1)
def db (s : S) : Script m S F := comm (d s) (single (B,1))
def cd (s : S) : Script m S F := comm (single (C,1)) (d s)
def ab (s : S) : Script m S F := comm az (db s)

def letter (s : S) : Cell m S F
  | 2,0 => d s
  | 2,1 => db s
  | 1,0 => cd s
  | 0,1 => ab s
  | 1,2 => comm (cd s) az
  | 0,2 => comm (ab s) (single (C,1))
  | _,_ => []

def join (x y : Cell m S F) : Cell m S F := fun i j =>
  comm (x i (third i j)) (y (third i j) j)

def cell (w : List S) : Cell m S F :=
  (rounds join w.length (w.map letter)).headD unit

/-- The balanced replacement for `Spelling.mid`. -/
def mid (w : List S) : Script m S F := cell w 2 0

section Value
variable [Ring R] [Algebra K R] [Algebra F R]
    {eqs : O → List S × Option (List S)} (φ : Presented eqs →+* R)

def Reads (x : Cell m S F) (r : R) : Prop :=
  ∀ i j, i ≠ j → eval (U φ F m) (x i j) = t (pt i) (pt j) r

lemma join_reads (x y : Cell m S F) (a b : R) (hx : Reads φ x a) (hy : Reads φ y b) :
    Reads φ (join x y) (a*b) := by
  intro i j ij
  obtain ⟨h₁,h₂⟩ := third_ne ij
  exact transport _ (pt_ne h₁) (pt_ne h₂) (pt_ne ij) (hx _ _ h₁) (hy _ _ h₂)

lemma unit_reads : Reads φ (unit (m := m) (S := S) (F := F)) 1 := by
  have hD : eval (U φ F m) (one' (S := S)) = t ζ α 1 := by
    rw [one',D_val,coeff,map_one]
  intro i j ij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | skip
  · exact B_val φ
  · exact az_val φ
  · exact (transport _ (by simp) (by simp) (by simp) (C_val φ) hD).trans (by rw [mul_one]; rfl)
  · exact C_val φ
  · exact hD
  · exact (transport _ (by simp) (by simp) (by simp) hD (B_val φ)).trans (by rw [mul_one]; rfl)

lemma letter_reads (s : S) : Reads φ (letter (m := m) (F := F) s) (φ (coeff eqs (some s))) := by
  have hd := D_val (F := F) (m := m) φ (some s)
  have hdb : eval (U φ F m) (db s) = t ζ β (φ (coeff eqs (some s))) := by
    rw [db,d,transport _ (by simp) (by simp) (by simp) hd (B_val φ),mul_one]
  have hcd : eval (U φ F m) (cd s) = t β α (φ (coeff eqs (some s))) := by
    rw [cd,d,transport _ (by simp) (by simp) (by simp) (C_val φ) hd,one_mul]
  have hab : eval (U φ F m) (ab s) = t α β (φ (coeff eqs (some s))) := by
    rw [ab,transport _ (by simp) (by simp) (by simp) (az_val φ) hdb,one_mul]
  intro i j ij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | skip
  · exact hab
  · exact (transport _ (by simp) (by simp) (by simp) hab (C_val φ)).trans (by rw [mul_one]; rfl)
  · exact hcd
  · exact (transport _ (by simp) (by simp) (by simp) hcd (az_val φ)).trans (by rw [mul_one]; rfl)
  · exact hd
  · exact hdb

omit [Algebra K R] in
lemma value_prod (w : List S) : value φ w = (w.map fun s => φ (coeff eqs (some s))).prod := by
  induction w with
  | nil => exact value_nil φ
  | cons s w ih => rw [value_cons,ih,List.map_cons,List.prod_cons]

theorem cell_reads (w : List S) : Reads φ (cell (m := m) (F := F) w) (value φ w) := by
  have h : ∀ n, ∃ v, List.Forall₂ (Reads φ) (rounds join n (w.map (letter (m := m) (F := F)))) v ∧
      v.prod = value φ w := by
    intro n
    induction n with
    | zero =>
      refine ⟨_,?_,(value_prod φ w).symm⟩
      change List.Forall₂ _ (w.map _) (w.map _)
      rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
      exact fun s _ => letter_reads φ s
    | succ n ih =>
      obtain ⟨v,hv,e⟩ := ih
      obtain ⟨v',hv',e'⟩ := pair_rel (Reads φ) (join_reads φ) hv
      exact ⟨v',by rwa [rounds_succ],e'.trans e⟩
  obtain ⟨v,hv,e⟩ := h w.length
  have hl := rounds_length (join (m := m) (S := S) (F := F)) w.length (w.map letter)
    (by rw [List.length_map]; exact Nat.lt_two_pow_self.le)
  rw [cell,← e]
  revert hv hl
  generalize rounds join w.length (w.map (letter (m := m) (F := F))) = l
  intro hv hl
  cases hv with
  | nil => exact unit_reads φ
  | cons h h' =>
    cases h' with
    | nil => simpa using h
    | cons _ _ => simp at hl

/-- The balanced word evaluates to the same matrix as the original one. -/
theorem mid_val (w : List S) : eval (U φ F m) (mid w) = t ζ α (value φ w) :=
  cell_reads φ w 2 0 (by decide)
end Value

section Length
lemma comm_length {I : Type} (u v : Text I) : (comm u v).length = 2*(u.length+v.length) := by
  simp [Spelling.comm]; omega

def Short (n : ℕ) (x : Cell m S F) : Prop := ∀ i j, (x i j).length ≤ n

lemma unit_short : Short 34 (unit (m := m) (S := S) (F := F)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [unit,one',Spelling.comm,single]

lemma letter_short (s : S) : Short 34 (letter (m := m) (F := F) s) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [letter,d,db,cd,ab,az,Spelling.comm,single]

lemma rounds_short (n : ℕ) (w : List S) :
    ∀ x ∈ rounds join n (w.map (letter (m := m) (F := F))), Short (34*4^n) x := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    simpa using letter_short s
  | succ n ih =>
    rw [rounds_succ]
    have h₀ : 34*4^(n+1) = 4*(34*4^n) := by rw [pow_succ]; ring
    refine pair_all (f := join) (p := Short (34*4^n)) (q := Short (34*4^(n+1))) ?_ ?_ ih
    · intro x hx i j
      exact (hx i j).trans (by omega)
    · intro x y hx hy i j
      change (Spelling.comm (x i (third i j)) (y (third i j) j)).length ≤ _
      rw [comm_length]
      have h₁ := hx i (third i j)
      have h₂ := hy (third i j) j
      omega

theorem mid_length (w : List S) :
    (mid (m := m) (F := F) w).length ≤ 136*(w.length+1)^2 := by
  let n := Nat.clog 2 w.length
  have h₁ : w.length ≤ 2^n := Nat.le_pow_clog (by decide) _
  have h₂ : 2^n ≤ 2*(w.length+1) := by
    rcases Nat.lt_or_ge 1 w.length with h | h
    · have := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
      have hp : 0 < n := Nat.clog_pos (by decide) h
      have : 2^n = 2*2^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel hp]
      have : 2^(n-1) < w.length := by simpa [n,Nat.pred_eq_sub_one] using ‹2^_ < w.length›
      omega
    · have : n = 0 := Nat.clog_of_right_le_one h 2
      rw [this]; omega
  have hn : n ≤ w.length := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hs := rounds_short (m := m) (F := F) n w
  have h₃ : 34*4^n ≤ 136*(w.length+1)^2 := by
    have e : (4:ℕ)^n = 2^n*2^n := by rw [← mul_pow]; norm_num
    rw [e]
    nlinarith [Nat.mul_le_mul h₂ h₂]
  rw [mid,cell,rounds_stable join hn _ (by simpa using h₁)]
  revert hs
  generalize rounds join n (w.map (letter (m := m) (F := F))) = l
  intro hs
  cases l with
  | nil => exact (unit_short 2 0).trans (by nlinarith)
  | cons x l => exact (hs x List.mem_cons_self 2 0).trans h₃
end Length

end FiniteModules.Balanced
