import FiniteModules.Grid
import FiniteModules.Reduction

/-! Moving strategies between games whose questions and answers are only
described differently, and enlarging the question set of a table game. -/
noncomputable section
namespace FiniteModules.Carry
open MIPStar Matrix Finset
open scoped Kronecker Classical ComplexOrder

section Push
variable {A A' ι : Type} [Fintype A] [Fintype A'] [Fintype ι] [DecidableEq ι]

/-- Answer with a function of the measured value. -/
def push (s : A' → A) (P : POVM A' ι) : POVM A ι where
  E a := ∑ c, if s c = a then P.E c else 0
  posSemidef a := Matrix.posSemidef_sum _ fun c _ => by
    split
    · exact P.posSemidef c
    · exact .zero
  sum_eq_one := by
    rw [sum_comm]
    simpa using P.sum_eq_one
end Push

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def form (ψ : I × J → ℂ) (M : Matrix I I ℂ) (N : Matrix J J ℂ) : ℝ :=
  (star ψ ⬝ᵥ ((M ⊗ₖ N) *ᵥ ψ)).re

omit [DecidableEq I] [DecidableEq J] in
lemma form_left {C : Type} (s : Finset C) (ψ : I × J → ℂ) (M : C → Matrix I I ℂ)
    (N : Matrix J J ℂ) : form ψ (∑ c ∈ s, M c) N = ∑ c ∈ s, form ψ (M c) N := by
  induction s using Finset.induction_on with
  | empty => simp [form]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,← ih]
    simp only [form,add_kronecker,add_mulVec,dotProduct_add,Complex.add_re]

omit [DecidableEq I] [DecidableEq J] in
lemma form_right {C : Type} (s : Finset C) (ψ : I × J → ℂ) (M : Matrix I I ℂ)
    (N : C → Matrix J J ℂ) : form ψ M (∑ c ∈ s, N c) = ∑ c ∈ s, form ψ M (N c) := by
  induction s using Finset.induction_on with
  | empty => simp [form]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,← ih]
    simp only [form,kronecker_add,add_mulVec,dotProduct_add,Complex.add_re]

omit [DecidableEq I] [DecidableEq J] in
lemma form_ite (ψ : I × J → ℂ) (M : Matrix I I ℂ) (N : Matrix J J ℂ) (p q : Prop) :
    form ψ (if p then M else 0) (if q then N else 0) = if p ∧ q then form ψ M N else 0 := by
  by_cases p <;> by_cases q <;> simp_all [form]

variable {X Y A B X' Y' A' B' : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']

/-- Play on translated questions and translate the answers back. -/
def pull (f : X → X') (g : Y → Y') (s : A' → A) (t : B' → B)
    (S : QStrategy X' Y' A' B' I J) : QStrategy X Y A B I J where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := push s (S.alice (f x))
  bob y := push t (S.bob (g y))

omit [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
lemma pull_corr (f : X → X') (g : Y → Y') (s : A' → A) (t : B' → B)
    (S : QStrategy X' Y' A' B' I J) (x : X) (y : Y) (a : A) (b : B) :
    (pull f g s t S).corr x y a b =
      ∑ c, ∑ d, if s c = a ∧ t d = b then S.corr (f x) (g y) c d else 0 := by
  change form S.ψ (∑ c, _) (∑ d, _) = _
  rw [form_left]
  refine sum_congr rfl fun c _ => ?_
  rw [form_right]
  exact sum_congr rfl fun d _ => form_ite _ _ _ _ _

omit [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
lemma pull_win (f : X → X') (g : Y → Y') (s : A' → A) (t : B' → B)
    (S : QStrategy X' Y' A' B' I J) (x : X) (y : Y) (V : A → B → Bool) :
    (∑ a, ∑ b, if V a b then (pull f g s t S).corr x y a b else 0) =
      ∑ c, ∑ d, if V (s c) (t d) then S.corr (f x) (g y) c d else 0 := by
  have h (a : A) (b : B) : (if V a b then (pull f g s t S).corr x y a b else 0) =
      ∑ c, ∑ d, if s c = a then (if t d = b then
        (if V (s c) (t d) then S.corr (f x) (g y) c d else 0) else 0) else 0 := by
    rw [pull_corr]
    by_cases hv : V a b
    · rw [if_pos hv]
      refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      by_cases h₁ : s c = a
      · by_cases h₂ : t d = b
        · simp [h₁,h₂,hv]
        · simp [h₂]
      · simp [h₁]
    · rw [if_neg hv]
      symm
      refine sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_
      by_cases h₁ : s c = a
      · by_cases h₂ : t d = b
        · simp [h₁,h₂,hv]
        · simp [h₂]
      · simp [h₁]
  simp only [h]
  calc
    _ = ∑ a, ∑ c, ∑ d, ∑ b, if s c = a then (if t d = b then
        (if V (s c) (t d) then S.corr (f x) (g y) c d else 0) else 0) else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, if s c = a then (if t d = b then
        (if V (s c) (t d) then S.corr (f x) (g y) c d else 0) else 0) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      simp

/-- Translating a strategy preserves its winning probability. -/
theorem pull_prob (G : Game X Y A B) (H : Game X' Y' A' B') (f : X → X') (g : Y → Y')
    (s : A' → A) (t : B' → B)
    (law : ∀ F : X' → Y' → ℝ, ∑ x, ∑ y, H.μ x y * F x y = ∑ x, ∑ y, G.μ x y * F (f x) (g y))
    (win : ∀ x y c d, H.V (f x) (g y) c d = G.V x y (s c) (t d))
    (S : QStrategy X' Y' A' B' I J) : H.winProb S.corr = G.winProb (pull f g s t S).corr := by
  unfold Game.winProb
  rw [law fun x y => ∑ a, ∑ b, if H.V x y a b then S.corr x y a b else 0]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [pull_win]
  simp only [win]

/-- A game whose questions are images of the questions of `G`, and whose
predicate reads the answers through `s,t`, has no larger value. -/
theorem carry (G : Game X Y A B) (H : Game X' Y' A' B') (f : X → X') (g : Y → Y')
    (s : A' → A) (t : B' → B)
    (law : ∀ F : X' → Y' → ℝ, ∑ x, ∑ y, H.μ x y * F x y = ∑ x, ∑ y, G.μ x y * F (f x) (g y))
    (win : ∀ x y c d, H.V (f x) (g y) c d = G.V x y (s c) (t d)) :
    H.qValue ≤ G.qValue :=
  H.qValue_le G.qValue_nonneg fun _ _ _ _ _ _ S =>
    (pull_prob G H f g s t law win S).le.trans (G.le_qValue (pull f g s t S))

section Pad
open Grid
/-- Add an impossible play whose question number enlarges the table. -/
def pad (N : ℕ) (v : List Play) : List Play := (N - size v,0,8,8) :: v

lemma pad_size {N : ℕ} {v : List Play} (h : size v ≤ N) : size (pad N v) = N := by
  unfold size at h ⊢
  simp only [pad,List.map_cons,List.sum_cons,size]
  omega

lemma pad_mem {N x y a b : ℕ} {v : List Play} (ha : a < 8) :
    (x,y,a,b) ∈ pad N v ↔ (x,y,a,b) ∈ v := by
  rw [pad,List.mem_cons]
  refine or_iff_right fun h => ?_
  have : a = 8 := congrArg (fun p : Play => p.2.2.1) h
  omega

variable {N : ℕ} {v : List Play}

theorem pad_yes (h : Perfect (game v)) : Perfect (game (pad N v)) := by
  obtain ⟨d,e,S,hS⟩ := h
  have hs : 0 < size v := Nat.succ_pos _
  let f : Fin (size (pad N v)) → Fin (size v) := fun x =>
    if h : x.val < size v then ⟨x.val,h⟩ else ⟨0,hs⟩
  let T : Strategy (game (pad N v)) d e := {
    ψ := S.ψ
    norm_ψ := S.norm_ψ
    alice x := S.alice (f x)
    bob y := S.bob (f y) }
  have hT : (game (pad N v)).toGame.winProb T.corr = 1 := by
    refine win _ _ T.corr_isProb fun x y a b hp => ?_
    rw [pad_mem a.isLt] at hp
    obtain ⟨hx,hy⟩ := big v hp
    have ex : f x = ⟨x.val,hx⟩ := dif_pos hx
    have ey : f y = ⟨y.val,hy⟩ := dif_pos hy
    change S.corr (f x) (f y) a b = 0
    refine le_antisymm ?_ (S.corr_isProb.1 _ _ _ _)
    have := entry v S.corr S.corr_isProb (f x) (f y) a b (by rw [ex,ey]; exact hp)
    rwa [hS,sub_self,mul_zero] at this
  exact ⟨d,e,T,hT⟩

theorem pad_no (hN : size v ≤ N) {K : ℝ} (hK : 0 < K) (h : (game v).qValue ≤ 1 - 1/K) :
    (game (pad N v)).qValue ≤ 1 - 1/((N:ℝ)^2*K) := by
  have hs : 1 ≤ size v := Nat.succ_pos _
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hs.trans hN
  have hsz := pad_size hN
  have hK₁ : 1/K ≤ 1 := by
    have := (game v).toGame.qValue_nonneg
    change (game v).toGame.qValue ≤ _ at h
    linarith
  have hc : 1/((N:ℝ)^2*K) ≤ 1 := by
    rw [one_div,mul_inv,← one_div K]
    have : ((N:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hs.trans hN))
    exact mul_le_one₀ this (by positivity) hK₁
  refine (game (pad N v)).toGame.qValue_le (by linarith) fun I J _ _ _ _ S => ?_
  let ι : Fin (size v) → Fin (size (pad N v)) := Fin.castLE (by rw [hsz]; exact hN)
  let T : QStrategy (Fin (size v)) (Fin (size v)) (Fin 8) (Fin 8) I J := {
    ψ := S.ψ
    norm_ψ := S.norm_ψ
    alice x := S.alice (ι x)
    bob y := S.bob (ι y) }
  have hT : (game v).toGame.winProb T.corr ≤ 1 - 1/K := ((game v).toGame.le_qValue T).trans h
  have e₁ := sum_cells v T.corr T.corr_isProb
  have e₂ := sum_cells (pad N v) S.corr S.corr_isProb
  rw [Grid.total] at e₁ e₂
  rw [show (size (pad N v) : ℝ) = N by exact_mod_cast hsz] at e₂
  have nn (x y a b) : 0 ≤ cell (pad N v) S.corr x y a b := by
    unfold cell
    split
    · exact le_rfl
    · exact S.corr_isProb.1 _ _ _ _
  have same (x y : Fin (size v)) (a b : Fin 8) :
      cell v T.corr x y a b = cell (pad N v) S.corr (ι x) (ι y) a b := by
    rw [cell_eq,cell_eq]
    exact if_congr (pad_mem a.isLt).symm rfl rfl
  have inj : Function.Injective ι := Fin.castLE_injective _
  have sub (F : Fin (size (pad N v)) → ℝ) (hF : ∀ x, 0 ≤ F x) : ∑ x, F (ι x) ≤ ∑ x, F x := by
    rw [← sum_image (s := univ) (g := ι) (f := F) fun _ _ _ _ h => inj h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hF x
  have le : (∑ x, ∑ y, ∑ a, ∑ b, cell v T.corr x y a b) ≤
      ∑ x, ∑ y, ∑ a, ∑ b, cell (pad N v) S.corr x y a b := by
    simp only [same]
    refine (sum_le_sum fun x _ => sub (fun y => ∑ a, ∑ b, cell (pad N v) S.corr (ι x) y a b)
      fun y => sum_nonneg fun a _ => sum_nonneg fun b _ => nn _ _ _ _).trans ?_
    exact sub (fun x => ∑ y, ∑ a, ∑ b, cell (pad N v) S.corr x y a b)
      fun x => sum_nonneg fun y _ => sum_nonneg fun a _ => sum_nonneg fun b _ => nn _ _ _ _
  rw [e₁,e₂] at le
  have one : (1:ℝ) ≤ (size v:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hs)
  have low : 1/K ≤ (N:ℝ)^2 * (1 - (game (pad N v)).toGame.winProb S.corr) := by
    refine le_trans ?_ le
    have : 1/K ≤ 1 - (game v).toGame.winProb T.corr := by linarith
    calc 1/K = 1*(1/K) := (one_mul _).symm
      _ ≤ _ := mul_le_mul one this (by positivity) (by positivity)
  have : 1/((N:ℝ)^2*K) ≤ 1 - (game (pad N v)).toGame.winProb S.corr := by
    rw [mul_comm ((N:ℝ)^2) K,← div_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith
end Pad

end FiniteModules.Carry
