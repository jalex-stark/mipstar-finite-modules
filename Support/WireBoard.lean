import Support.WireAtoms

/-! A finite comparison template for one signed binary equation.
The six-line squares, matching witnesses and triangles have private
questions. The three operand names may alias after substitution. -/
noncomputable section
namespace Wire
open Code Joint Gadget
variable {P L V R : Type}
abbrev aux3 (i : Fin 3) : Pin (P ⊕ Fin 3) := inner i a
abbrev mask (o : P) (i j : Site) : Pin P := (o,Vanish.Context.pair Prod.fst i j)

def triangle (o : P) (n : Bool) (i j k : Site) (x y z : Pin P) : Code P :=
  hide (matchAt (.inl o) (i+j) (aux3 0) ⋏₀ matchAt (.inl o) (j+k) (aux3 1) ⋏₀
    matchAt (.inl o) (i+k) (aux3 2) ⋏₀ three n (aux3 0) (aux3 1) (aux3 2) ⋏₀
    equalOn (outer (mask o i j)) (aux3 0) (outer x) ⋏₀
    equalOn (outer (mask o j k)) (aux3 1) (outer y) ⋏₀
    equalOn (outer (mask o i k)) (aux3 2) (outer z))

abbrev Port (L : Type) := Unit ⊕ Site ⊕ (L × Site × Site)
abbrev root : Port L := .inl ()
abbrev tran (s : Site) : Pin (Port L) := (.inr (.inl s),a)
abbrev slot (l : L) (i j : Site) : Pin (Port L) := (.inr (.inr (l,i,j)),a)

abbrev edge (i j : Site) : Term L → Pin (Port L) := Term.edge tran slot i j

abbrev IJ := {p : Site × Site // p.1 ≠ p.2}
abbrev IJK := {p : Site × Site × Site // p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2}

def common : Code (Port L) :=
  link (tran 0) (root,fun _ => false) ⋏₀ three false (tran east) (tran north) (tran Gadget.both) ⋏₀
    many (fun s : {i : Site // i ≠ 0} => matchAt root s.1 (tran s.1))

def moves (l : L) (i j k : Site) : Code (Port L) :=
  triangle root false i j k (slot l i j) (tran (j+k)) (slot l i k) ⋏₀
  triangle root false i j k (tran (i+j)) (slot l j k) (slot l i k)

def store (l : L) : Code (Port L) :=
  many (fun ij : IJ => matchAt root (ij.1.1+ij.1.2) (slot l ij.1.1 ij.1.2)) ⋏₀
  many (fun t : IJK => moves l t.1.1 t.1.2.1 t.1.2.2)

def board [Fintype L] (q : Equation L) : Code (Port L) :=
  common ⋏₀ many store ⋏₀ triangle root q.neg 0 east north
    (edge 0 east q.x) (edge east north q.y) (edge 0 north q.z)

def X (D : Read V R) (p : Port L → V) (i : Site) := get D p (tran i)
def U (D : Read V R) (p : Port L → V) (l : L) (i j : Site) := get D p (slot l i j)

lemma read_edge (D : Read V R) (p : Port L → V) (i j : Site) (t : Term L) :
    get D p (edge i j t) = Term.edge (X D p) (U D p) i j t := by cases t <;> rfl

end Wire
