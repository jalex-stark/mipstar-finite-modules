import Support.RootInfiniteWords

/-! Exact tuple and stabilizer equations for the action on the bit
quotient with any number of relators. The finite test alphabets are
unchanged from QuotTests. -/
noncomputable section
open Filter Topology Finset Sec5 Sec5.Selected Sec5.Tables Sec7 Sec7.BinTransport
open Sec4.Characters Stabilizer
namespace Improve.Bit
variable {ι G C B D : Type} {Λ : Type} {m : ℕ} {f : Filter ι} {q : ι → Sample G}
    {rel : Λ → List (G ⊕ G)} {R : Rules (V m) C B D (G ⊕ G)}


section Test
variable [Fintype C] [Fintype B]

theorem Holds.infinite_tuple (h : Holds f q rel) (x : Tables q m) :
    Good f (fun i => Selected.cost R (q i)) x ↔ TupleLaw R rel (value f x) := by
  rw [cost_eq_zero]
  constructor
  · intro t
    refine ⟨t (.inl ()),fun v w => t (.inr (.inl (v,w))),?_,?_⟩
    · intro c v
      rw [value,h.infinite_letter]
      exact t (.inr (.inr (.inl (c,v))))
    · intro b
      rw [value,h.infinite_letter]
      exact t (.inr (.inr (.inr b)))
  · intro k
    rintro (_|⟨v,w⟩|⟨c,v⟩|b)
    · exact k.zero
    · exact k.add v w
    · have eq := k.constant c v
      rw [value,h.infinite_letter] at eq
      exact eq
    · have eq := k.stab b
      rw [value,h.infinite_letter] at eq
      exact eq
end Test

variable {a : V m → Space f q}

theorem TupleLaw.infinite_path (h : Holds f q rel) (ha : TupleLaw R rel a) (l : List C) :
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
    rw [hw,free_mul,ih,← h.infinite_on_word,target]
    exact ha.constant c _

theorem TupleLaw.infinite_fixedList (h : Holds f q rel) (ha : TupleLaw R rel a) (l : List (B ⊕ B)) :
    free f (product (subgen R) l) (a R.first) = a R.first := by
  have one : free f (1 : FreeGroup G) (a R.first) = a R.first := by
    obtain ⟨p,hp⟩ := onto f (a R.first)
    rw [← hp,free_read]
    simp only [Stabilizer.act_one]
  have stab (b : B) : free f (Decompose.signed G (R.stab b)) (a R.first) = a R.first := by
    rw [← h.infinite_on_word]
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

theorem TupleLaw.infinite_kernel (h : Holds f q rel) (ha : TupleLaw R rel a) (o : Orbit R rel)
    (s : G ⊕ G) (v : V m) (hv : v (column o.col s) = 0) :
    move f rel (gen rel s) (a v) = a v := by
  by_cases hz : v = 0
  · rw [hz,ha.zero,map_zero]
  obtain ⟨l,hl⟩ := o.shear s v hv hz
  have eq := congrArg (fun w => move f rel w (a R.first)) hl
  dsimp only at eq
  rw [h.infinite_on_word,h.infinite_on_word,free_mul,free_mul,ha.infinite_fixedList h,ha.infinite_path h,o.reaches v hz] at eq
  rw [gen,h.infinite_on_word]
  exact eq

end Improve.Bit
