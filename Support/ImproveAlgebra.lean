import Support.ImproveSequence
import Support.RootAction

/-!
The fixed-word laws on good sequences follow from the actual root module lemma.
The finite construction uses a group of bit sequences modulo vanishing Hamming
distance. The hypotheses identify the fixed relations, not the word laws.
-/
noncomputable section
open Filter Topology Sec4.Characters Sec5 Sec5.Selected Sec5.Tables Sec5.Linearize
open Sec7.BinTransport Sec7.Counting SteinbergAction Finset
namespace Improve.Bit
variable {ι G C B D S O U : Type} [Fintype B] [Fintype C]
    [AddCommGroup U] {m : ℕ} {f : Filter ι} {q : ι → Sample G}
    {R : Rules (V m) C B D (G ⊕ G)} {d : S → Fin m → D}
    {rrel : O → List S × Option (List S)}

abbrev Bits (q : ι → Sample G) := ∀ i, (q i).α → Bool
abbrev Tables (q : ι → Sample G) (m : ℕ) := ∀ i, Family m (q i)

def bits (x : Tables q m) (v : V m) : Bits q := fun i => (x i).bit v

def ext (a : Fin m → U) (v : V m) : U :=
  ((univ.filter (fun i => v i ≠ 0)).toList.map a).sum

lemma ext_coord (a : Fin m → U) (j : Fin m) : ext a (coord j) = a j := by
  have eq : univ.filter (fun i => coord j i ≠ 0) = {j} := by
    ext i
    by_cases h : j = i
    · subst i; simp [coord]
    · simp [coord,h,Ne.symm h]
  simp [ext,eq]

structure Model (f : Filter ι) (q : ι → Sample G) (R : Rules (V m) C B D (G ⊕ G))
    (d : S → Fin m → D) (T : Roots m (Presented rrel) U)
    (read : Bits q → U) : Prop where
  zero : read (fun _ _ => false) = 0
  xor : ∀ a b, read (fun i j => Bool.xor (a i j) (b i j)) = read a + read b
  eq : ∀ a b, read a = read b ↔
    Tendsto (fun i => err (q i).P (a i) (b i)) f (𝓝 0)
  compatible : ∀ x : Tables q m, Good f (fun i => cost R (q i)) x ↔
    ∃ a : T.W, ∀ v, read (bits x v) = ext a.val v
  letter : ∀ s j, ∃ k, j ≠ k ∧ R.col (d s j) = coord k ∧
    ∀ a : Bits q, read (fun i => push (permutations (q i).τ (R.root (d s j))) (a i)) =
      T.x j k (monomial rrel [s]) (read a)

variable {T : Roots m (Presented rrel) U} {read : Bits q → U}

lemma Model.near (h : Model f q R d T read) (x y : Tables q m)
    (eq : ∀ v, read (bits x v) = read (bits y v)) : Near f x y := by
  have ht : Tendsto (fun i => ∑ v, err (q i).P ((x i).bit v) ((y i).bit v)) f (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finset_sum (univ : Finset (V m))
      (fun v _ => (h.eq _ _).mp (eq v))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ => dist_nonneg
  intro i
  apply Sec5.Tables.dist_le
  intro v
  exact single_le_sum (f := fun w => err (q i).P ((x i).bit w) ((y i).bit w))
    (fun w _ => err_nn _ _ _) (mem_univ v)

lemma Model.neg (h : Model f q R d T read) (b : Bits q) : -(read b) = read b := by
  symm
  apply eq_neg_of_add_eq_zero_left
  rw [← h.xor]
  simpa using h.zero

theorem Model.step (h : Model f q R d T read) (s : S) (x : Tables q m)
    (a : T.W) (hx : ∀ v, read (bits x v) = ext a.val v) (v : V m) :
    read (bits (fun i => op R d (q i) s (x i)) v) =
      ext (T.act (monomial rrel [s]) a).val v := by
  let L (ds : List (Fin m)) : Bits q :=
    fun i => combine R (permutations (q i).τ) (x i) (ds.map (d s))
  let w := T.act (monomial rrel [s]) a
  suffices ∀ ds : List (Fin m), read (L ds) = (ds.map w.val).sum by
    exact this (univ.filter (fun i => v i ≠ 0)).toList
  intro ds
  induction ds with
  | nil => exact h.zero
  | cons j ds ih =>
    obtain ⟨k,hjk,hc,hact⟩ := h.letter s j
    let b := bits x (R.col (d s j))
    let u : Bits q := fun i => push (permutations (q i).τ (R.root (d s j))) (b i)
    have eb : read b = a.val k := by rw [show b = bits x (R.col (d s j)) from rfl,hc,hx,ext_coord]
    have hu : read u + read b = w.val j := by
      rw [show w.val j = _ from T.act_apply (monomial rrel [s]) a hjk, ← eb, sub_eq_add_neg,
        h.neg]
      exact congrArg (fun z => z + read b) (hact b)
    change read (fun i l => Bool.xor (Bool.xor (u i l) (b i l)) (L ds i l)) = _
    rw [h.xor (fun i l => Bool.xor (u i l) (b i l)) (L ds), h.xor u b, ih,hu]
    simp

theorem Model.algebra (h : Model f q R d T read) : Algebra f R d rrel q := by
  letI := T.leftModule
  have words (w : List S) (x : Tables q m) (a : T.W)
      (hx : ∀ v, read (bits x v) = ext a.val v) (v : V m) :
      read (bits (fun i => eval (op R d (q i)) w (x i)) v) =
        ext (eval (act rrel) w a).val v := by
    induction w generalizing v with
    | nil => exact hx v
    | cons s w ih => exact h.step s _ _ ih v
  constructor
  · intro s x hx
    obtain ⟨a, ha⟩ := (h.compatible x).mp hx
    exact (h.compatible _).mpr ⟨_, h.step s x a ha⟩
  · intro l x hx
    obtain ⟨a,ha⟩ := (h.compatible x).mp hx
    apply h.near
    intro v
    rw [words _ x a ha, (act_satisfies rrel (M := T.W)).law l a]
    cases (rrel l).2 with
    | some w => exact (words w x a ha v).symm
    | none =>
      change ext (fun _ => (0:U)) v = read (fun _ _ => false)
      rw [h.zero]
      simp [ext]

end Improve.Bit
