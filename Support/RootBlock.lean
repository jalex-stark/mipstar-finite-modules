import Support.RootBlockBase

/-! Elementary block roots, their Heisenberg relation, and a word of
length |I| * |J| in ordinary roots for a rectangular block. -/
noncomputable section
namespace RootBlock
variable {R N I J K L : Type} [Ring R] [DecidableEq N] [Fintype N]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {i : I ↪ N} {j : J ↪ N} {k : K ↪ N} {l : L ↪ N}

lemma linear (h : ∀ a b, i a ≠ j b) (X Y : Matrix I J R) :
    (1 + place i j X) * (1 + place i j Y) = 1 + place i j (X+Y) := by
  rw [place_add,add_mul,one_mul,mul_add,mul_one,vanish i j i j (fun b a => (h a b).symm)]
  abel

def blockRoot (h : ∀ a b, i a ≠ j b) (X : Matrix I J R) : (Matrix N N R)ˣ where
  val := 1 + place i j X
  inv := 1 + place i j (-X)
  val_inv := by rw [linear h,add_neg_cancel,place_zero,add_zero]
  inv_val := by rw [linear h,neg_add_cancel,place_zero,add_zero]

theorem add (h : ∀ a b, i a ≠ j b) (X Y : Matrix I J R) :
    blockRoot h (X+Y) = blockRoot h X * blockRoot h Y :=
  Units.ext (linear h X Y).symm

@[simp] theorem zero (h : ∀ a b, i a ≠ j b) :
    blockRoot h (0 : Matrix I J R) = 1 := by
  apply Units.ext
  change 1 + place i j (0 : Matrix I J R) = 1
  rw [place_zero,add_zero]

theorem commute (hij : ∀ a b, i a ≠ j b) (hkl : ∀ c d, k c ≠ l d)
    (hjk : ∀ b c, j b ≠ k c) (hli : ∀ d a, l d ≠ i a)
    (X : Matrix I J R) (Y : Matrix K L R) :
    blockRoot hij X * blockRoot hkl Y = blockRoot hkl Y * blockRoot hij X := by
  apply Units.ext
  change (1 + place i j X) * (1 + place k l Y) = (1 + place k l Y) * (1 + place i j X)
  simp only [add_mul,mul_add,one_mul,mul_one,vanish i j k l hjk,vanish k l i j hli]
  abel

theorem commutator (hij : ∀ a b, i a ≠ j b) (hjk : ∀ b c, j b ≠ k c)
    (hik : ∀ a c, i a ≠ k c) (X : Matrix I J R) (Y : Matrix J K R) :
    YesRead.comm (blockRoot hij X) (blockRoot hjk Y) = blockRoot hik (X*Y) := by
  have e : blockRoot hij X * blockRoot hjk Y =
      blockRoot hik (X*Y) * blockRoot hjk Y * blockRoot hij X := by
    apply Units.ext
    change (1 + place i j X) * (1 + place j k Y) =
      (1 + place i k (X*Y)) * (1 + place j k Y) * (1 + place i j X)
    simp only [add_mul,mul_add,one_mul,mul_one,
      vanish i k j k (fun c b => (hjk b c).symm),
      vanish i k i j (fun c a => (hik a c).symm),
      vanish j k i j (fun c a => (hik a c).symm),zero_mul,place_mul]
    abel
  rw [YesRead.comm,e,← mul_assoc,mul_inv_cancel_right,mul_inv_cancel_right]

theorem single [DecidableEq I] [DecidableEq J] (h : ∀ a b, i a ≠ j b)
    (a : I) (b : J) (r : R) :
    blockRoot h (Matrix.single a b r) = YesRead.root (h a b) r :=
  Units.ext (congrArg (1 + ·) (place_single i j a b r))

theorem product (h : ∀ a b, i a ≠ j b) (X : Matrix I J R) :
    blockRoot h X = ((Finset.univ : Finset (I × J)).toList.map
      (fun p => YesRead.root (h p.1 p.2) (X p.1 p.2))).prod := by
  classical
  let f (p : I × J) : Matrix I J R := Matrix.single p.1 p.2 (X p.1 p.2)
  have step (t : List (I × J)) :
      blockRoot h (t.map f).sum = (t.map (fun p => YesRead.root (h p.1 p.2) (X p.1 p.2))).prod := by
    induction t with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,add,ih,List.map_cons,List.prod_cons]
      rw [show blockRoot h (f x) = _ from single h x.1 x.2 (X x.1 x.2)]
  have e := step Finset.univ.toList
  rw [Finset.sum_map_toList,Fintype.sum_prod_type] at e
  have eq : (∑ a, ∑ b, f (a,b)) = X := (Matrix.matrix_eq_sum_single X).symm
  rwa [eq] at e

end RootBlock
