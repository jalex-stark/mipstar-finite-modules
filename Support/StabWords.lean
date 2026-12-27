import Support.StabSample

/-!
Fixed-word transport on a selected finite piece. The comparison cost counts
ambient relator failures and motion under the subgroup list separately.
-/
noncomputable section
open Finset Filter Topology Sec7 Sec7.Certificate Sec5 Sec5.Tables Sec5.Selected
open Sec7.BinTransport (push permutations)
namespace Stabilizer

variable {G I V C B D ι : Type} {Λ : Type*} (q : Sample G)

def act (w : FreeGroup G) (b : q.α → Bool) := push (ambient q w) b

@[simp] theorem act_one (b : q.α → Bool) : act q 1 b = b := by
  rw [act,map_one]
  rfl

theorem act_mul (x y : FreeGroup G) (b : q.α → Bool) :
    act q (x*y) b = act q x (act q y b) := by
  rw [act, map_mul]
  rfl

theorem act_letter (s : G ⊕ G) (b : q.α → Bool) :
    act q (Decompose.signed G s) b = push (permutations q.τ s) b := by
  cases s <;> simp [act, Decompose.signed, ambient, permutations]
  rfl

theorem keeps_word : Preserves q.P (ambient q) := by
  have keep (g : FreeGroup G) (a : q.α) (h : a ∈ q.P) : ambient q g a ∈ q.P := by
    rw [← inner_val q g (⟨a,h⟩ : ↥q.P)]
    exact (inner q g _).property
  exact fun g x => ⟨fun h => by simpa using keep g⁻¹ _ h,keep g x⟩

theorem act_iso (w : FreeGroup G) (b c : q.α → Bool) :
    err q.P (act q w b) (act q w c) = err q.P b c := err_push (keeps_word q) _ _ _

theorem act_inv (w : FreeGroup G) (b : q.α → Bool) :
    err q.P (act q w⁻¹ b) b = err q.P (act q w b) b := by
  rw [← act_iso q w (act q w⁻¹ b) b, ← act_mul, mul_inv_cancel, act_one, err_comm]

def aggregate [Fintype Λ] (rel : Λ → List (G ⊕ G)) :=
  (Cells.error (restrict q) rel : ℝ) / Fintype.card ↥q.P

theorem aggregate_nn [Fintype Λ] (rel : Λ → List (G ⊕ G)) : 0 ≤ aggregate q rel :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem aggregate_zero [Fintype Λ] (rel : Λ → List (G ⊕ G)) {f : Filter ι}
    (Q : ι → Sample G)
    (hm : ∀ l, Tendsto (fun n => Selected.moved (Q n) rel l) f (𝓝 0)) :
    Tendsto (fun n => aggregate (Q n) rel) f (𝓝 0) := by
  simp only [aggregate, Cells.error, Nat.cast_sum, sum_div, count_eq]
  simpa only [sum_const_zero] using tendsto_finset_sum univ (fun l _ => hm l)

theorem compare_words (w v : FreeGroup G) (b : q.α → Bool) :
    err q.P (act q w b) (act q v b) ≤
      (LocalGap.err (inner q w⁻¹) (inner q v⁻¹) : ℝ) / Fintype.card ↥q.P := by
  rw [err,failure_on_piece,Counting.failure_card,card_univ]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro he
  have hv := congrArg Subtype.val he
  rw [inner_val,inner_val,map_inv,map_inv] at hv
  have eq : act q w b a.val = act q v b a.val := congrArg b hv
  simpa [eq] using (mem_filter.mp ha).2

/-- Equalities in the ambient quotient give an explicit finite loss
coefficient independent of the sample and of the bit. -/
theorem compare_quotient [Fintype Λ] (rel : Λ → List (G ⊕ G)) (w v : FreeGroup G)
    (he : PresentedGroup.mk (Prepared.presentation rel) w =
      PresentedGroup.mk (Prepared.presentation rel) v) :
    ∃ k : ℕ, ∀ (q : Sample G) b, err q.P (act q w b) (act q v b) ≤ k * aggregate q rel := by
  have hi : PresentedGroup.mk (Prepared.presentation rel) w⁻¹ =
      PresentedGroup.mk (Prepared.presentation rel) v⁻¹ := by rw [map_inv,map_inv,he]
  obtain ⟨k,hk⟩ := derive hi
  refine ⟨k,fun q b => (compare_words q w v b).trans ?_⟩
  rw [aggregate, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hr := LocalGap.moved_bound (inner q) (Cells.error_bounds (restrict q) rel) hk
  rw [map_mul,map_inv (inner q) v⁻¹,← LocalGap.err_right (inner q v⁻¹),
    mul_assoc,inv_mul_cancel,mul_one,one_mul] at hr
  exact_mod_cast hr

def product (u : I → FreeGroup G) (w : List I) := (w.map u).prod

theorem product_motion [Fintype I] [Nonempty I] (u : I → FreeGroup G)
    (w : List I) (b : q.α → Bool) :
    err q.P (act q (product u w) b) b ≤ w.length * motion q u b := by
  induction w with
  | nil => simp [product,err_self]
  | cons s w ih =>
    have hc : product u (s :: w) = u s * product u w := by simp [product]
    rw [hc,act_mul]
    refine (err_triangle _ _ (act q (u s) b) _).trans ?_
    rw [act_iso, List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih (le_worst (fun i => err q.P (act q (u i) b) b) s)

/-- All uses of membership in the stabilizer reduce to this purely
algebraic witness, with no error or measure statements in the input. -/
def Related (rel : Λ → List (G ⊕ G)) (u : I → FreeGroup G) (w v : FreeGroup G) : Prop :=
  ∃ p : List I, PresentedGroup.mk (Prepared.presentation rel) w =
    PresentedGroup.mk (Prepared.presentation rel) (v * product u p)

theorem related_bound [Fintype Λ] [Fintype I] [Nonempty I]
    (rel : Λ → List (G ⊕ G)) (u : I → FreeGroup G) (w v : FreeGroup G)
    (hr : Related rel u w v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (q : Sample G) b, err q.P (act q w b) (act q v b) ≤
      L * (aggregate q rel + motion q u b) := by
  obtain ⟨p,hp⟩ := hr
  obtain ⟨k,hk⟩ := compare_quotient rel _ _ hp
  refine ⟨(k:ℝ) + p.length,by positivity,?_⟩
  intro q b
  apply (err_triangle _ _ (act q (v * product u p) b) _).trans
  rw [act_mul q v (product u p),act_iso]
  have hpq := hk q b
  rw [act_mul q v (product u p)] at hpq
  refine (add_le_add hpq (product_motion q u p b)).trans ?_
  · have hm : 0 ≤ motion q u b := by rw [motion_eq]; exact moved_nn _ _ _
    linarith only [mul_nonneg (Nat.cast_nonneg k (α:=ℝ)) hm,
      mul_nonneg (Nat.cast_nonneg p.length (α:=ℝ)) (aggregate_nn q rel)]

/-- A single loss coefficient works for any fixed finite family of relations. -/
theorem family_bound [Fintype Λ] [Fintype I] [Nonempty I] {K : Type} [Fintype K]
    (rel : Λ → List (G ⊕ G)) (u : I → FreeGroup G) (w v : K → FreeGroup G)
    (valid : K → Prop) (hr : ∀ k, valid k → Related rel u (w k) (v k)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (q : Sample G) b k, valid k →
      err q.P (act q (w k) b) (act q (v k) b) ≤ L * (aggregate q rel + motion q u b) := by
  classical
  have h (k : K) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (q : Sample G) b, valid k →
      err q.P (act q (w k) b) (act q (v k) b) ≤ L * (aggregate q rel + motion q u b) := by
    by_cases h : valid k
    · obtain ⟨l,hn,hl⟩ := related_bound rel u _ _ (hr k h)
      exact ⟨l,hn,fun q b _ => hl q b⟩
    · exact ⟨0,le_rfl,fun _ _ hv => (h hv).elim⟩
  choose L hn hl using h
  refine ⟨∑ k, L k, sum_nonneg (fun k _ => hn k),?_⟩
  intro q b k hk
  have hm : 0 ≤ motion q u b := by rw [motion_eq]; exact moved_nn _ _ _
  exact (hl k q b hk).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (fun i _ => hn i) (mem_univ k)) (add_nonneg (aggregate_nn q rel) hm))

end Stabilizer
