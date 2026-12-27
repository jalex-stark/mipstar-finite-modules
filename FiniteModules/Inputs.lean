import FiniteModules.PolyFile
import FiniteModules.Machine
import LeanMipstar.Diagonal.Recognizer

/-! For a recursively enumerable language the clock word is a fixed frame around
the input bits, so it is printed in polynomial time. -/
noncomputable section
namespace FiniteModules.Poly
open MIPStar.Machine hiding step
open Scanner Head Sec5.Linearize

theorem words {L : List Bool → Prop} (hL : REPred L) :
    ∃ (S O : Type) (_ : Fintype S) (_ : Finite O) (eqs : O → List S × Option (List S))
      (w : List Bool → List S), (letI := finEnc S; PolyTime w) ∧
      ∀ z, L z ↔ ModuleDetected eqs (w z) := by
  classical
  obtain ⟨P,hP⟩ := MIPStar.Diagonal.recognizer hL
  let M := machine (delta P)
  let w := fun z : List Bool => Stack.input (render P (init [z]))
  refine ⟨Stack.Letter (Option (Cell P)) (Control P),_,inferInstance,inferInstance,
    Stack.rel M,w,?_,fun z => ?_⟩
  · letI : DEnc (Stack.Letter (Option (Cell P)) (Control P)) := finEnc _
    let bit : Bool → Stack.Letter (Option (Cell P)) (Control P) :=
      fun b => .l (some (zeroReg P,some b))
    let pre : List (Stack.Letter (Option (Cell P)) (Control P)) :=
      .B :: ((pack P (init [[]]).st (List.finRange (count P))).reverse.map fun x => .l (some x))
    let post : List (Stack.Letter (Option (Cell P)) (Control P)) :=
      [.r none,.C,.q (.inl (address P 0))]
    refine ((PolyTime.const pre).listAppend ((PolyTime.listMap PolyTime.id.listReverse
      ((fixed bit).comp PolyTime.snd)).listAppend (PolyTime.const post))).congr fun z => ?_
    congr 1
    simp [w,pre,post,bit,render,image,config,state,Stack.input,Stack.word,
      initial_pack P z,List.map_reverse,List.append_assoc,Function.comp_def]
    rfl
  · exact ((hP z).trans (simulation P (init [z]))).trans (detect_iff M (det _) _)

end FiniteModules.Poly
