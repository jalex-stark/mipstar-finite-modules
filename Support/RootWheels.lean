import Support.RootLayout

/-! Three blocks for the full group. Four blocks and a single
source for the stabilizer of a prescribed coordinate. -/
noncomputable section
namespace RootCycle

private lemma spin {V : Type} (r : V → V)
    (h : ∀ x y, x = y ∨ r x = y ∨ r (r x) = y ∨ r (r (r x)) = y) :
    ∀ x y, ∃ n : ℕ, n ≤ 3 ∧ r^[n] x = y := by
  intro x y
  rcases h x y with e|e|e|e
  · exact ⟨0,by decide,e⟩
  · exact ⟨1,by decide,e⟩
  · exact ⟨2,by decide,e⟩
  · exact ⟨3,by decide,e⟩

def ambient (m k : ℕ) (hk : 2 ≤ k) (e : m = 3*k) :
    Layout (Fin 3) Empty k (fun _ : Fin m => True) := by
  let u : (Fin 3 × Fin k) ≃ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,e])
  let b : Fin 3 → Fin k ↪ Fin m := fun v =>
    ⟨fun a => u (v,a), fun _ _ h => congrArg Prod.snd (u.injective h)⟩
  have cover (x : Fin m) : ∃ v a, b v a = x := by
    obtain ⟨⟨v,a⟩,rfl⟩ := u.surjective x
    exact ⟨v,a,rfl⟩
  exact {
    b := b
    z := Empty.elim
    apart := fun _ _ ne _ _ h => ne (congrArg Prod.fst (u.injective h))
    extra := fun z => Empty.elim z
    source := fun x => .inl (cover x)
    allowed := fun _ _ => trivial
    target := fun x _ => cover x
    rot := fun i => i + 1
    step := by decide
    twice := by decide
    covers := spin _ (by decide)
    start := 0
    degree := hk }

def parabolic (m k : ℕ) (hk : 2 ≤ k) (e : m = 4*k+1) (i : Fin m) :
    Layout (Fin 4) Unit k (fun j : Fin m => j ≠ i) := by
  let u : (Fin 4 × Fin k) ≃ { j : Fin m // j ≠ i } := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_subtype_compl (fun j => j = i),Fintype.card_subtype_eq,Fintype.card_fin]
    omega)
  let b : Fin 4 → Fin k ↪ Fin m := fun v =>
    ⟨fun a => (u (v,a)).val, fun _ _ h => congrArg Prod.snd (u.injective (Subtype.ext h))⟩
  let z : Unit ↪ Fin m := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have cover (x : Fin m) (ne : x ≠ i) : ∃ v a, b v a = x := by
    obtain ⟨⟨v,a⟩,h⟩ := u.surjective ⟨x,ne⟩
    exact ⟨v,a,congrArg Subtype.val h⟩
  exact {
    b := b
    z := fun _ => z
    apart := fun _ _ ne _ _ h => ne (congrArg Prod.fst (u.injective (Subtype.ext h)))
    extra := fun _ v _ a => (u (v,a)).property.symm
    source := fun x => by
      by_cases h : x = i
      · exact .inr ⟨(),(),h.symm⟩
      exact .inl (cover x h)
    allowed := fun v a => (u (v,a)).property
    target := cover
    rot := fun j => j + 1
    step := by decide
    twice := by decide
    covers := spin _ (by decide)
    start := 0
    degree := hk }

def index (m : ℕ) (h : 4 ≤ m) : Improve.Bit.Canonical.Index m where
  base := ⟨0,by omega⟩
  pick i := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  ne i := by
    split
    · intro e
      have z : i.val = 1 := congrArg Fin.val e
      omega
    · rename_i ne
      exact fun e => ne (congrArg Fin.val e)

end RootCycle
