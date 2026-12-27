import Support.QuotBits
import Support.StabProjection

/-! Characterize good table sequences by exact equations on the bit quotient.
The orbit identities then imply the kernel equations on every coordinate. -/
noncomputable section
open Filter Topology Finset Sec5 Sec5.Selected Sec5.Tables Sec7 Sec7.BinTransport
open Sec4.Characters Stabilizer
namespace Improve.Bit
variable {ι G C B D : Type} {Λ : Type*} {m : ℕ} {f : Filter ι} {q : ι → Sample G}
    {rel : Λ → List (G ⊕ G)} {R : Rules (V m) C B D (G ⊕ G)}

def value (f : Filter ι) (x : Tables q m) (v : V m) := read f (bits x v)

structure TupleLaw (R : Rules (V m) C B D (G ⊕ G))
    (rel : Λ → List (G ⊕ G)) (a : V m → Space f q) : Prop where
  zero : a 0 = 0
  add : ∀ v w, a (v+w) = a v + a w
  constant : ∀ c v, move f rel (gen rel (R.constant c)) (a v) = a (R.action c v)
  stab : ∀ b, move f rel (gen rel (R.stab b)) (a R.first) = a R.first

section Test
variable [Fintype C] [Fintype B]

lemma cost_eq_zero (x : Tables q m) : Good f (fun i => Selected.cost R (q i)) x ↔
    ∀ t, read (q := q) f (fun i => lhs R (permutations (q i).τ) (x i) t) =
      read (q := q) f (fun i => Tables.rhs R (x i) t) := by
  let p (t : Test (V m) C B) (i : ι) := err (q i).P
    (lhs R (permutations (q i).τ) (x i) t) (Tables.rhs R (x i) t)
  simp only [read_eq]
  constructor
  · intro h t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => err_nn _ _ _) (fun _ => test_le _ _ _ _)
  · intro h
    have ht : Tendsto (fun i => ∑ t, p t i) f (𝓝 0) := by
      simpa only [sum_const_zero] using tendsto_finset_sum univ
        (fun t _ => (h t : Tendsto (p t) f (𝓝 0)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => defect_nn _ _ _) (fun i => defect_le _ _ _ fun t =>
        single_le_sum (f := fun t => p t i) (fun _ _ => err_nn _ _ _) (mem_univ t))

theorem Holds.tuple [Fintype Λ] (h : Holds f q rel) (x : Tables q m) :
    Good f (fun i => Selected.cost R (q i)) x ↔ TupleLaw R rel (value f x) := by
  rw [cost_eq_zero]
  constructor
  · intro t
    refine ⟨t (.inl ()),fun v w => t (.inr (.inl (v,w))),?_,?_⟩
    · intro c v
      rw [value,h.letter]
      exact t (.inr (.inr (.inl (c,v))))
    · intro b
      rw [value,h.letter]
      exact t (.inr (.inr (.inr b)))
  · intro k
    rintro (_|⟨v,w⟩|⟨c,v⟩|b)
    · exact k.zero
    · exact k.add v w
    · have eq := k.constant c v
      rw [value,h.letter] at eq
      exact eq
    · have eq := k.stab b
      rw [value,h.letter] at eq
      exact eq
end Test

variable [Fintype Λ] {a : V m → Space f q}

theorem TupleLaw.path (h : Holds f q rel) (ha : TupleLaw R rel a) (l : List C) :
    free f (word R l) (a R.first) = a (target R l) := by
  induction l with
  | nil =>
    have one : word R [] = 1 := by simp [Stabilizer.word,product]
    rw [one,target]
    obtain ⟨p,hp⟩ := onto f (a R.first)
    rw [← hp,free_read]
    simp only [Stabilizer.act_one]
  | cons c l ih =>
    have hw : word R (c::l) = Decompose.signed G (R.constant c) * word R l := by
      simp [Stabilizer.word,product]
    rw [hw,free_mul,ih,← h.on_word,target]
    exact ha.constant c _

theorem TupleLaw.fixedList (h : Holds f q rel) (ha : TupleLaw R rel a) (l : List (B ⊕ B)) :
    free f (product (subgen R) l) (a R.first) = a R.first := by
  have one : free f (1 : FreeGroup G) (a R.first) = a R.first := by
    obtain ⟨p,hp⟩ := onto f (a R.first)
    rw [← hp,free_read]
    simp only [Stabilizer.act_one]
  have stab (b : B) : free f (Decompose.signed G (R.stab b)) (a R.first) = a R.first := by
    rw [← h.on_word]
    exact ha.stab b
  induction l with
  | nil => simpa [product] using one
  | cons b l ih =>
    have hw : product (subgen R) (b::l) = subgen R b * product (subgen R) l := by simp [product]
    rw [hw,free_mul,ih]
    cases b with
    | inl b => exact stab b
    | inr b =>
      change free f (Decompose.signed G (R.stab b))⁻¹ _ = _
      have z := free_mul f (Decompose.signed G (R.stab b))⁻¹
        (Decompose.signed G (R.stab b)) (a R.first)
      rw [inv_mul_cancel, one, stab] at z
      exact z.symm

theorem TupleLaw.kernel (h : Holds f q rel) (ha : TupleLaw R rel a) (o : Orbit R rel)
    (s : G ⊕ G) (v : V m) (hv : v (column o.col s) = 0) :
    move f rel (gen rel s) (a v) = a v := by
  by_cases hz : v = 0
  · rw [hz,ha.zero,map_zero]
  obtain ⟨l,hl⟩ := o.shear s v hv hz
  have eq := congrArg (fun w => move f rel w (a R.first)) hl
  dsimp only at eq
  rw [h.on_word,h.on_word,free_mul,free_mul,ha.fixedList h,ha.path h,o.reaches v hz] at eq
  rw [gen,h.on_word]
  exact eq

end Improve.Bit
