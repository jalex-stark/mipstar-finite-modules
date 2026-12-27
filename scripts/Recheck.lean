import LeanChecker.Replay
import Lean.Util.ForEachExpr

/-! Send every declaration a theorem depends on through the kernel again,
over Mathlib. Axioms, unsafe and partial declarations are rejected on the way.
Usage: `lake env lean --run scripts/Recheck.lean MODULE THEOREM`. -/

open Lean
namespace Recheck

def isLibrary (m : Name) : Bool :=
  ["Init", "Lean", "Std", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
   "LeanSearchClient", "ImportGraph", "ProofWidgets"].any (fun s => s.toName.isPrefixOf m)

def references (c : ConstantInfo) : IO NameSet := do
  let result ← IO.mkRef ({} : NameSet)
  let add (e : Expr) : IO Unit := e.forEach fun
    | .const n _ | .proj n _ _ => result.modify (·.insert n)
    | _ => pure ()
  add c.type
  if let some v := c.value? (allowOpaque := true) then add v
  match c with
  | .inductInfo x => for n in x.all ++ x.ctors do result.modify (·.insert n)
  | .ctorInfo x => result.modify (·.insert x.induct)
  | .recInfo x =>
    for n in x.all do result.modify (·.insert n)
    for r in x.rules do
      result.modify (·.insert r.ctor)
      add r.rhs
  | _ => pure ()
  result.get

def run (mod root : Name) : IO Unit := do
  let env ← importModules #[{module := mod}] {} (level := .private)
  let kernel := env.toKernelEnv
  let owner (n : Name) : IO Name := do
    let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"no owner for {n}"
    return env.header.moduleNames[i.toNat]!
  let mut todo := #[root]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut mods : NameSet := {}
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let m ← owner n
    if isLibrary m then continue
    mods := mods.insert m
    let some c := kernel.find? n | throw <| IO.userError s!"missing {n}"
    if c.isUnsafe || c.isPartial || c matches .axiomInfo _ then
      throw <| IO.userError s!"axiom, unsafe or partial declaration {n}"
    decls := decls.insert n c
    for d in ← references c do
      unless seen.contains d do
        seen := seen.insert d
        todo := todo.push d
  let baseMods := env.header.moduleNames.filter isLibrary
  let base ← importModules (baseMods.map fun n => {module := n}) {} (level := .private)
  for (n,_) in decls.toList do
    if (base.toKernelEnv.find? n).isSome then throw <| IO.userError s!"already in base {n}"
  IO.println s!"Rechecking {decls.size} declarations from {mods.toList.length} modules."
  let result := (← base.replay' decls).toKernelEnv
  let mut proofs := 0
  for (n,c) in decls.toList do
    let some d := result.find? n | throw <| IO.userError s!"not replayed {n}"
    unless d.type == c.type do throw <| IO.userError s!"changed type {n}"
    if d matches .thmInfo _ then proofs := proofs + 1
  IO.println s!"PASS {root} ({decls.size} declarations, {proofs} theorems)"

end Recheck

def main (args : List String) : IO Unit := do
  let [mod, root] := args | throw <| IO.userError "expected MODULE THEOREM"
  initSearchPath (← findSysroot)
  Recheck.run mod.toName root.toName
