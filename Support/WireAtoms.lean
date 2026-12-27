import Support.WireCode

noncomputable section
namespace Wire
open Joint Code Vanish
variable {P V R : Type}

abbrev outer {T : Type} (u : Pin P) : Pin (P ⊕ T) := send Sum.inl u
abbrev inner {T : Type} (i : T) (f : Bit) : Pin (P ⊕ T) := (Sum.inr i,f)
infixr:55 " ⋏₀ " => Wire.Code.both

def two (x y : Pin P) : Code P :=
  hide (link (inner () a) (outer x) ⋏₀ link (inner () b) (outer y))

def three (n : Bool) (x y z : Pin P) : Code P :=
  hide (link (inner () a) (outer x) ⋏₀ link (inner () b) (outer y) ⋏₀
    link (inner () g) (outer z) ⋏₀ link (inner () (Context.parity a b g)) (inner () (fun _ => n)))

def equalOn (s x y : Pin P) : Code P :=
  hide (link (inner false a) (outer s) ⋏₀ link (inner false b) (outer x) ⋏₀
    link (inner true a) (outer s) ⋏₀ link (inner true b) (outer y) ⋏₀
    link (inner false (Context.select a b)) (inner true (Context.select a b)))

variable (D : Read V R) (p : P → V)
theorem pass_two (x y : Pin P) : (two x y).Pass D p ↔
    ∃ t, D t a = get D p x ∧ D t b = get D p y := by
  simp only [two,pass_hide,pass_both,pass_link]
  exact ⟨fun ⟨t,h⟩ => ⟨t (),h⟩, fun ⟨t,h⟩ => ⟨fun _ => t,h⟩⟩

theorem pass_three (n : Bool) (x y z : Pin P) : (three n x y z).Pass D p ↔
    ∃ t, D t a = get D p x ∧ D t b = get D p y ∧ D t g = get D p z ∧
    D t (Context.parity a b g) = D t (fun _ => n) := by
  simp only [three,pass_hide,pass_both,pass_link]
  exact ⟨fun ⟨t,h⟩ => ⟨t (),h⟩, fun ⟨t,h⟩ => ⟨fun _ => t,h⟩⟩

theorem pass_equalOn (s x y : Pin P) : (equalOn s x y).Pass D p ↔
    ∃ l r, D l a = get D p s ∧ D l b = get D p x ∧ D r a = get D p s ∧
    D r b = get D p y ∧ D l (Context.select a b) = D r (Context.select a b) := by
  simp only [equalOn,pass_hide,pass_both,pass_link]
  exact ⟨fun ⟨t,h⟩ => ⟨t false,t true,h⟩,
    fun ⟨l,r,h⟩ => ⟨fun i => if i then r else l,h⟩⟩

abbrev aux7 (i : Fin 7) : Pin (P ⊕ Fin 7) := inner i a

def square (x y : Pin P) : Code P :=
  hide (three false (outer x) (aux7 0) (aux7 2) ⋏₀
    three false (aux7 1) (outer y) (aux7 3) ⋏₀ three false (aux7 4) (aux7 5) (aux7 6) ⋏₀
    three false (outer x) (aux7 1) (aux7 4) ⋏₀ three false (aux7 0) (outer y) (aux7 5) ⋏₀
    three true (aux7 2) (aux7 3) (aux7 6))

def check (k : Gadget.Bit) (x y : Pin P) := if k=0 then two x y else square x y

def matchAt (o : P) (s : Gadget.Site) (x : Pin P) :=
  many fun i : Bool => check (Gadget.bit i s) (o,Context.axis Prod.fst i) x

end Wire
