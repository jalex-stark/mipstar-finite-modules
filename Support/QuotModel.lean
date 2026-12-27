import Support.QuotRoot

/-! The compatible root tuples are exactly the good sequences, modulo
vanishing Hamming error. This yields the full algebra input for finite
correction on arbitrary selected samples. -/
noncomputable section
open Filter Topology Sec5 Sec5.Selected Sec5.Tables Sec5.Linearize SteinbergAction
open Sec4.Characters Stabilizer
namespace Improve.Bit
variable {ι G C B D S O : Type} {Λ : Type*} {m : ℕ} {f : Filter ι} {q : ι → Sample G}
    {rel : Λ → List (G ⊕ G)} {R : Rules (V m) C B D (G ⊕ G)}
    {eqs : O → List S × Option (List S)} {d : S → Fin m → D}
    {L : System m (Presented eqs) (GroupOf rel)} {o : Orbit R rel} [Fintype Λ]

theorem Shape.constant (p : Shape o d L) (h : Holds f q rel)
    {a : V m → Space f q} (ha : TupleLaw R rel a) {l k : Fin m}
    (hlk : l ≠ k) (v : V m) :
    (roots h L).x l k 1 (a v) = a (RankTail.transv l k v) := by
  obtain ⟨c,hc,hv⟩ := p.unit l k hlk
  change move f rel (L.x l k 1) (a v) = _
  rw [← hc,ha.constant,hv]

theorem Shape.compatible (p : Shape o d L) (h : Holds f q rel)
    {a : V m → Space f q} (ha : TupleLaw R rel a) :
    (roots h L).Compatible (fun j => a (coord j)) := by
  constructor
  · intro l k i hlk hki r
    have unit : Fixes (roots h L) (a (coord i)) i 1 := by
      intro u v huv hvi
      rw [p.constant h ha huv]
      congr 1
      funext j
      simp [RankTail.transv_apply,coord,hvi.symm]
    have letters (s : S) : Fixes (roots h L) (a (coord i)) i (monomial eqs [s]) := by
      intro u v huv hvi
      obtain ⟨g,he,hc⟩ := p.letters u v huv s
      change move f rel (L.x u v (monomial eqs [s])) (a (coord i)) = _
      rw [← he]
      exact ha.kernel h o g _ (by simp [hc,coord,hvi.symm])
    exact fixes _ _ _ unit letters r l k hlk hki
  · intro i j hij
    rw [p.constant h ha hij, ← ha.add]
    have eq : RankTail.transv i j (coord j) = coord j + coord i := by
      rw [RankTail.transv,show coord j j = 1 by simp [coord]]
      rfl
    rw [eq]

theorem Shape.tuple (p : Shape o d L) (h : Holds f q rel) (a : (roots h L).W) :
    TupleLaw R rel (ext a.val) := by
  refine ⟨ext_zero _,ext_add _,?_,?_⟩
  · intro c v
    obtain ⟨i,j,hij,he,ha⟩ := p.constants c
    rw [he,ha]
    exact unit_move (roots h L) a hij v
  · intro b
    obtain ⟨i,r,hi,he⟩ := p.stabilizers b
    rw [he]
    exact fix_kernel (roots h L) a hi r _ (o.fixed b)

variable [Fintype B] [Fintype C]

theorem Shape.model (p : Shape o d L) (h : Holds f q rel) :
    Model f q R d (roots h L) (read f) where
  zero := rfl
  xor := read_xor f
  eq := read_eq f
  compatible x := by
    rw [h.tuple x]
    constructor
    · intro ha
      exact ⟨⟨_,p.compatible h ha⟩,ext_eq _ ha.zero ha.add⟩
    · rintro ⟨a,ha⟩
      rw [show value f x = ext a.val from funext ha]
      exact p.tuple h a
  letter s j := by
    obtain ⟨k,hjk,col,he⟩ := p.rows s j
    refine ⟨k,hjk,col,?_⟩
    intro a
    rw [← h.letter,he]
    rfl

theorem Shape.algebra (p : Shape o d L) (q : ι → Sample G)
    (h : ∀ l, Tendsto (fun i => Selected.moved (q i) rel l) f (𝓝 0)) :
    Algebra f R d eqs q :=
  (p.model (f := f) (q := q) h).algebra

end Improve.Bit
