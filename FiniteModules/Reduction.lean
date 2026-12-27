import FiniteModules.Effective
import FiniteModules.Diagonal
import FiniteModules.Machine
import FiniteModules.Transfer

/-! Conditional assembly. This file separates the group and
verifier constructions from the four general statements in StageA.
No construction or compiler premise occurs in StageA itself. -/
noncomputable section
namespace FiniteModules
open MIPStar Filter Sec5.Linearize Parameters Sec4.Characters
open Nat.Partrec (Code)

def Regular (G : Code → CGame) : Prop :=
  Computable G ∧ ∀ c, (G c).nA = 8 ∧ (G c).nB = 8 ∧ (G c).toGame.total ≠ 0

def Perfect (C : CGame) : Prop :=
  ∃ d e : ℕ, ∃ S : Strategy C d e, C.toGame.winProb S.corr = 1

theorem perfect_value {C : CGame} (h : Perfect C) : C.qValue = 1 := by
  obtain ⟨d,e,S,hS⟩ := h
  exact le_antisymm C.toGame.qValue_le_one (hS ▸ C.toGame.le_qValue S)

theorem finish {G : Code → CGame} {b : Code → ℕ} (hg : Regular G)
    (hb : Computable b) (yes : ∀ c, (c.eval 0).Dom → Perfect (G c))
    (no : NoRapid G b) : HaltingReducesToQValueGap := by
  obtain ⟨j,hj⟩ := uniform_gap no
  obtain ⟨L,hL⟩ := amplify_no
  let n := fun c => L * denominator b j c ^ 18
  have hd : Computable (denominator b j) :=
    Effective.pow.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const (j+2)) hb) (Computable.const (j+1))
  have hn : Computable n :=
    Primrec.nat_mul.to_comp.comp (Computable.const L)
      (Effective.pow.to_comp.comp hd (Computable.const 18))
  refine ⟨fun c => repeatCode (G c, n c),
    Effective.repeat_primrec.to_comp.comp (hg.1.pair hn), fun c => ?_⟩
  obtain ⟨ha,hb',ht⟩ := hg.2 c
  rw [repeat_exact]
  exact ⟨fun h => amplify_yes _ ha hb' ht (perfect_value (yes c h)) _,
    fun h => hL _ ha hb' ht _ (denominator_pos b j c) (hj c h)⟩

variable {m : ℕ} {S H O : Type} [Fintype S] [Fintype H] [Nonempty H] [Finite O]
  {eqs : O → List S × Option (List S)} {D : Layout m S H}

def Solved (D : Layout m S H) (w : List S) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (_ : Nonempty N)
    (A : Trial m S H N), A.Pass D w 0

/-- On all words in the same ring, not just on a sequence of machine inputs. -/
def Realize (eqs : O → List S × Option (List S)) (D : Layout m S H) : Prop :=
  ∀ w, ModuleDetected eqs w → Solved D w

/-- Fixed spelling algorithm on numbered inputs. No promise about the answer to any test. -/
def Printable (D : Layout m S H) : Prop :=
  ∃ f : H ⊕ H → ℕ, Function.Injective f ∧
    ∀ w : Code → List S, Numbered w →
      ∀ v : V m, Computable (fun c => (D.spell (w c) v).map f)

def Extract (D : Layout m S H) (w : Code → List S) (G : Code → CGame) (b : Code → ℕ) : Prop :=
  ∀ (p : ℕ → Code) (d e : ℕ → ℕ) (A : ∀ i, Strategy (G (p i)) (d i) (e i)),
    let k := fun i => scale b i (p i)
    Sec7.Smooth.Rapid atTop k (fun i => loss (C := G (p i)) (A i)) →
    ∃ (n : ℕ → Type) (_ : ∀ i, Fintype (n i)) (_ : ∀ i, DecidableEq (n i))
      (_ : ∀ i, Nonempty (n i)) (T : ∀ i, Trial m S H (n i)) (r : ℕ → ℝ),
      (∀ i, 0 ≤ r i) ∧ Sec7.Smooth.Rapid atTop k r ∧ ∀ i, (T i).Pass D (w (p i)) (r i)

theorem from_tests (alt : Published.ALT) (ready : Ready (Fintype.card S) m)
    (roots : NamedRoots eqs D) (aux : Auxiliary D) (amb : Ambient D) (par : Parabolic D)
    (realize : Realize eqs D) {w : Code → List S}
    (clock : ∀ c, (c.eval 0).Dom ↔ ModuleDetected eqs (w c))
    {G : Code → CGame} {b : Code → ℕ} (regular : Regular G) (hb : Computable b)
    (fit : ∀ j c, D.Fits (w c) (scale b j c))
    (complete : ∀ c, Solved D (w c) → Perfect (G c))
    (extract : Extract D w G b) : HaltingReducesToQValueGap := by
  apply finish regular hb (fun c h => complete c (realize _ ((clock c).mp h)))
  intro p hp d e A hA
  obtain ⟨n,fn,dn,nn,T,r,hr,rapid,pass⟩ := extract p d e A hA
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have h := transfer alt ready roots aux amb par U hu ((scale_top b p).mono_left hu)
    hr (fun j => (rapid j).mono_left hu) (w := fun i => w (p i)) (fun i => fit i (p i)) T pass
  obtain ⟨i,hi⟩ := h.exists
  exact hp i ((clock _).mpr hi)

abbrev AuxName (m : ℕ) (S : Type) [Fintype S] :=
  Axis m S × FieldOf (Fintype.card S) m

instance auxFinite (m : ℕ) (S : Type) [Fintype S] : Fintype (AuxName m S) :=
  Fintype.ofFinite _

instance auxInhabited (m : ℕ) (S : Type) [Fintype S] : Nonempty (AuxName m S) :=
  ⟨(.inr (.inl ()),0)⟩

/-- Includes the three actual quotient identities and the finite model on
the very same layout. The rank and field precede all word quantifiers. -/
def BuildGroups : Prop :=
  Published.EJPropertyT → Published.EJFinitePresentation → Published.Ozawa →
    ∀ (S O : Type) [Fintype S] [Fintype O] (eqs : O → List S × Option (List S)),
      Long eqs → ∀ m : ℕ, Ready (Fintype.card S) m →
      ∃ D : Layout m S (AuxName m S), Printable D ∧ NamedRoots eqs D ∧
        Auxiliary D ∧ Ambient D ∧ Parabolic D ∧ Realize eqs D

/-- A general game construction for signed tests. No implication about
halting, spectral certificates, or gaps is assumed of this compiler. -/
def BuildGame : Prop :=
  ∀ (m : ℕ) (S H : Type) [Fintype S] [Fintype H] [Nonempty H]
    (D : Layout m S H), Printable D → ∀ w : Code → List S, Numbered w →
    ∃ (G : Code → CGame) (b : Code → ℕ), Regular G ∧ Computable b ∧
      (∀ j c, D.Fits (w c) (scale b j c)) ∧
      (∀ c, Solved D (w c) → Perfect (G c)) ∧ Extract D w G b

/-- This is a proof of composition only. The final root must have type StageA. -/
theorem assemble (groups : BuildGroups) (game : BuildGame) : StageA := by
  intro alt propertyT fp ozawa
  obtain ⟨X,Q,E,fx,fq,fe,M,v,num,clock⟩ := clock_reduction
  obtain ⟨m,ready⟩ := (ranks (Fintype.card (Stack.Letter X Q))).exists
  obtain ⟨D,printable,roots,aux,amb,par,model⟩ :=
    groups propertyT fp ozawa _ _ (Stack.rel M) (clock_long M) m ready
  obtain ⟨G,b,reg,hb,fit,yes,extract⟩ := game _ _ _ D printable _ num
  exact from_tests alt ready roots aux amb par model clock reg hb fit yes extract

end FiniteModules
