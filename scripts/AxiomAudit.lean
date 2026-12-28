/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Lean

/-!
# Axiom audit

`lake env lean --run scripts/AxiomAudit.lean Library ...` imports the libraries, visits every constant
declared in their modules (private and automatically generated ones too), and follows every constant
that their types and values mention, through Mathlib and core Lean. It fails if a module declares an
axiom, or if an axiom other than `propext`, `Classical.choice`, and `Quot.sound` is reached. A proof with
`sorry` reaches `sorryAx`.
-/

open Lean

namespace AxiomAudit

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants mentioned in the type and value of a constant. -/
def usedConstants (info : ConstantInfo) : Array Name :=
  let fromValue := match info with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  info.type.getUsedConstants ++ fromValue

/-- All axioms reachable from `roots`. -/
partial def reach (find : Name → Option ConstantInfo) (roots : Array Name) : NameSet := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  let mut stack := roots
  while h : 0 < stack.size do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    if let some info := find c then
      if info matches .axiomInfo _ then axioms := axioms.insert c
      for d in usedConstants info do
        unless visited.contains d do stack := stack.push d
  return axioms

end AxiomAudit

open AxiomAudit in
unsafe def main (args : List String) : IO UInt32 := do
  let libraries := args.map String.toName
  if libraries.isEmpty then
    IO.eprintln "name at least one library"
    return 1
  initSearchPath (← findSysroot)
  let env ← importModules (libraries.toArray.map fun m => { module := m }) {}
  let kernel := env.checked.get
  let mut roots : Array Name := #[]
  let mut declared : Array Name := #[]
  for (c, info) in kernel.constants.map₁ do
    let some i := env.getModuleIdxFor? c | continue
    if libraries.any (·.isPrefixOf env.header.moduleNames[i.toNat]!) then
      roots := roots.push c
      if info matches .axiomInfo _ then declared := declared.push c
  let axioms := (reach kernel.find? roots).toList
  let extra := axioms.filter (!allowed.contains ·)
  if roots.isEmpty then
    IO.eprintln "no constants found"
    return 1
  unless declared.isEmpty && extra.isEmpty do
    let users := roots.filter fun c =>
      (kernel.find? c).any fun info => (usedConstants info).any (extra.contains ·)
    IO.eprintln s!"axioms declared: {declared}\naxioms outside the allowed set: {extra}\nused by: {users}"
    return 1
  IO.println s!"{args}: {roots.size} declarations, axioms {axioms}"
  return 0
