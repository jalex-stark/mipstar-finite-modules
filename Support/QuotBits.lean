import Support.ImproveAlgebra
import Support.StabWords

/-!
The additive quotient of all bit sequences by vanishing normalized Hamming
distance on the selected pieces. Free words act isometrically. If the
finitely many relators move a vanishing proportion of the points, this
action descends to the fixed presented group.
-/
noncomputable section
open Filter Topology Sec5 Sec5.Selected Sec5.Tables Sec7 Sec7.BinTransport
namespace Improve.Bit
variable {ι G : Type} {Λ : Type*} (f : Filter ι) (q : ι → Sample G)

def same : Setoid (Bits q) where
  r a b := Tendsto (fun i => err (q i).P (a i) (b i)) f (𝓝 0)
  iseqv := by
    constructor
    · intro a
      simp only [err_self]; exact tendsto_const_nhds
    · intro a b h
      simpa only [err_comm _ (b _) (a _)] using h
    · intro a b c h k
      have t := h.add k
      rw [zero_add] at t
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
        (fun _ => err_nn _ _ _) (fun _ => err_triangle _ _ _ _)

def Space := Quotient (same f q)
variable {q}
def read (b : Bits q) : Space f q := Quotient.mk (same f q) b

theorem read_eq (b c : Bits q) : read f b = read f c ↔
    Tendsto (fun i => err (q i).P (b i) (c i)) f (𝓝 0) :=
  Quotient.eq

instance : Zero (Space f q) := ⟨read (q := q) f fun _ _ => false⟩
instance : Neg (Space f q) := ⟨id⟩
instance : Add (Space f q) where
  add := Quotient.lift₂ (s₁ := same f q) (s₂ := same f q)
    (fun a b => read (q := q) f (fun i j => Bool.xor (a i j) (b i j))) (by
      intro a b a' b' ha hb
      have h := ((read_eq f a a').mp (Quotient.sound ha)).add
        ((read_eq f b b').mp (Quotient.sound hb))
      rw [zero_add] at h
      apply (read_eq f _ _).mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => err_nn _ _ _) (fun _ => err_xor _ _ _ _ _))

theorem read_xor (a b : Bits q) :
    read (q := q) f (fun i j => Bool.xor (a i j) (b i j)) = read f a + read f b := rfl

theorem onto (u : Space f q) : ∃ b : Bits q, read f b = u := Quotient.exists_rep u

instance : AddCommGroup (Space f q) where
  add_assoc a b c := by
    obtain ⟨a,rfl⟩ := onto f a
    obtain ⟨b,rfl⟩ := onto f b
    obtain ⟨c,rfl⟩ := onto f c
    simp only [← read_xor]
    congr 1
    funext i j
    cases a i j <;> cases b i j <;> cases c i j <;> rfl
  zero_add a := by
    obtain ⟨a,rfl⟩ := onto f a
    change read (q := q) f (fun _ _ => false) + read f a = _
    simp [← read_xor]
  add_zero a := by
    obtain ⟨a,rfl⟩ := onto f a
    change read f a + read (q := q) f (fun _ _ => false) = _
    simp [← read_xor]
  neg_add_cancel a := by
    obtain ⟨a,rfl⟩ := onto f a
    change read f a + read f a = read (q := q) f (fun _ _ => false)
    simp [← read_xor]
  add_comm a b := by
    obtain ⟨a,rfl⟩ := onto f a
    obtain ⟨b,rfl⟩ := onto f b
    simp only [← read_xor]
    congr 1
    funext i j
    cases a i j <;> cases b i j <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma twice (x : Space f q) : x + x = 0 := neg_add_cancel x

def free (w : FreeGroup G) : Space f q →+ Space f q where
  toFun := Quotient.lift (s := same f q)
    (fun a => read (q := q) f (fun i => Stabilizer.act (q i) w (a i))) (by
      intro a b h
      apply (read_eq f _ _).mpr
      simp only [Stabilizer.act_iso]
      exact h)
  map_zero' := rfl
  map_add' a b := by
    obtain ⟨a,rfl⟩ := onto f a
    obtain ⟨b,rfl⟩ := onto f b
    rfl

lemma free_read (w : FreeGroup G) (a : Bits q) :
    free f w (read f a) = read (q := q) f (fun i => Stabilizer.act (q i) w (a i)) := rfl

lemma free_mul (w v : FreeGroup G) (a : Space f q) :
    free f (w*v) a = free f w (free f v a) := by
  obtain ⟨a,rfl⟩ := onto f a
  simp only [free_read, Stabilizer.act_mul]

variable (rel : Λ → List (G ⊕ G))
abbrev GroupOf := PresentedGroup (Prepared.presentation rel)
def gen (s : G ⊕ G) : GroupOf rel :=
  PresentedGroup.mk (Prepared.presentation rel) (Decompose.signed G s)

def move (g : GroupOf rel) : Space f q →+ Space f q :=
  free f ((PresentedGroup.mk_surjective (Prepared.presentation rel) g).choose)

variable {rel f}
def Holds (f : Filter ι) (q : ι → Sample G) (rel : Λ → List (G ⊕ G)) :=
  ∀ l, Tendsto (fun i => Selected.moved (q i) rel l) f (𝓝 0)

variable [Fintype Λ]
theorem Holds.on_word (h : Holds f q rel) (w : FreeGroup G) (a : Space f q) :
    move f rel (PresentedGroup.mk (Prepared.presentation rel) w) a = free f w a := by
  let x := PresentedGroup.mk (Prepared.presentation rel) w
  obtain ⟨k,hk⟩ := Stabilizer.compare_quotient rel _ _
    ((PresentedGroup.mk_surjective (Prepared.presentation rel) x).choose_spec)
  obtain ⟨a,rfl⟩ := onto f a
  have t := (Stabilizer.aggregate_zero rel q h).const_mul (k : ℝ)
  rw [mul_zero] at t
  apply (read_eq f _ _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => err_nn _ _ _) (fun i => hk (q i) (a i))

theorem Holds.mul (h : Holds f q rel) (g u : GroupOf rel) (a : Space f q) :
    move f rel (g*u) a = move f rel g (move f rel u a) := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ g
  obtain ⟨v,rfl⟩ := PresentedGroup.mk_surjective _ u
  rw [← map_mul, h.on_word, h.on_word, h.on_word, free_mul]

theorem Holds.letter (h : Holds f q rel) (s : G ⊕ G) (a : Bits q) :
    move f rel (gen rel s) (read f a) =
      read (q := q) f (fun i => push (permutations (q i).τ s) (a i)) := by
  simp only [gen, h.on_word, free_read, Stabilizer.act_letter]

end Improve.Bit
