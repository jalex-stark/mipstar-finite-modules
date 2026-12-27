import Support.WireSampler
import LeanMipstar.Game.Defs

/-! Separate the static shape from the four unbounded numbers needed
for one binary equation. Private bits use the equation number. Public
bits use only the variable, with zero reserved for the dummy variable. -/
noncomputable section
namespace FiniteModules.Addresses
open Gadget Wire

abbrev Args := ℕ × ℕ × ℕ × ℕ
abbrev Key := Port ℕ ⊕ (ℕ × ℕ)

local instance : Primcodable Site :=
  Primcodable.ofEquiv _ (Fintype.equivFin Site)

variable {E L T V : Type}

def bind (f : T → V) : Port T → Port V :=
  Sum.map id (Sum.map id (Prod.map f id))

theorem bind_injective {f : T → V} (hf : Function.Injective f) :
    Function.Injective (bind f) := by
  rintro (⟨⟩ | x | ⟨x,y⟩) (⟨⟩ | u | ⟨u,v⟩) <;> simp [bind]
  exact fun e h => ⟨hf e,h⟩

def value (f : L → ℕ) : Option L → ℕ
  | none => 0
  | some l => f l + 1

theorem value_injective {f : L → ℕ} (hf : Function.Injective f) :
    Function.Injective (value f) := by
  rintro (_|a) (_|b) <;> simp [value]
  exact @hf a b

def addr (q : E → Equation L) (idx : E → ℕ) (f : L → ℕ) : Ask q → Key
  | .inl x => .inl (bind (value f) x)
  | .inr ⟨e,h⟩ => .inr (idx e,(Fintype.equivFin (patch q e).H h).val)

def number (q : E → Equation L) (idx : E → ℕ) (f : L → ℕ) : Ask q → ℕ :=
  Encodable.encode ∘ addr q idx f

theorem injective (q : E → Equation L) {idx : E → ℕ} {f : L → ℕ}
    (hi : Function.Injective idx) (hf : Function.Injective f) :
    Function.Injective (number q idx f) := by
  apply Encodable.encode_injective.comp
  rintro (x|⟨e,h⟩) (y|⟨u,b⟩) he
  · exact congrArg Sum.inl (bind_injective (value_injective hf) (Sum.inl.inj he))
  · contradiction
  · contradiction
  · obtain ⟨eq,eq'⟩ := Prod.mk.inj (Sum.inr.inj he)
    have : e = u := hi eq
    subst u
    have : h = b := (Fintype.equivFin _).injective (Fin.ext eq')
    rw [this]

def args (e : ℕ) (f : L → ℕ) (q : Equation L) : Args :=
  (e,value f (name q.x),value f (name q.y),value f (name q.z))

def select (u : Args) : Wire.Pos → ℕ := ![u.2.1,u.2.2.1,u.2.2.2]

def key (s : Shape) (u : Args) : (test s).Loc → Key
  | .inl x => .inl (bind (select u) x)
  | .inr h => .inr (u.1,(Fintype.equivFin (test s).H h).val)

def code (s : Shape) (u : Args) (x : (test s).Loc) := Encodable.encode (key s u x)

theorem apply_wire (q : E → Equation L) (idx : E → ℕ) (f : L → ℕ) (e : E)
    (x : (patch q e).Loc) :
    code (shape (q e)) (args (idx e) f (q e)) x = number q idx f (wire q e x) := by
  have sub (i : Wire.Pos) :
      select (args (idx e) f (q e)) i = value f (plug (q e) i) := by
    fin_cases i <;> rfl
  rcases x with (x|x)
  · rcases x with (_|_|⟨i,p⟩)
    · rfl
    · rfl
    · simp only [number,Function.comp_apply,code,key,addr,wire,route,bind,Sum.map_inl,
        Sum.map_inr,Prod.map_apply,id_eq,sub]
  · rfl

theorem codePR (s : Shape) (x : (test s).Loc) : Primrec (fun u => code s u x) := by
  open Primrec in
    apply Primrec.encode.comp
    rcases x with (x|h)
    · apply sumInl.comp
      rcases x with (x|x|⟨i,p⟩)
      · exact const (.inl x : Port ℕ)
      · exact const (.inr (.inl x) : Port ℕ)
      · apply sumInr.comp
        apply sumInr.comp
        refine Primrec.pair ?_ (const p)
        fin_cases i
        · exact fst.comp snd
        · exact fst.comp (snd.comp snd)
        · exact snd.comp (snd.comp snd)
    · exact sumInr.comp (fst.pair (const (Fintype.equivFin (test s).H h).val))

end FiniteModules.Addresses
