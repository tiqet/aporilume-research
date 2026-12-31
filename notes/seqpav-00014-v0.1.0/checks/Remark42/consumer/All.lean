import Aporilume.SeqPAV.Variable
import Lean.Util.CollectAxioms

/-! Adapted from ../../Verify/Axioms.lean. Include private declarations of all project imports. -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  for (mod, i) in env.header.moduleNames.zipIdx do
    unless (`Aporilume).isPrefixOf mod do continue
    let mut thms := 0; let mut defs := 0; let mut other := 0
    let mut bad : Array Name := #[]; let mut used : NameSet := {}
    for c in env.header.moduleData[i]!.constNames do
      match env.checked.get.find? c with
      | some (.thmInfo _) => thms := thms + 1
      | some (.defnInfo d) => defs := defs + 1; if d.safety != .safe then bad := bad.push c
      | some (.axiomInfo _) | some (.opaqueInfo _) => bad := bad.push c
      | none => bad := bad.push c
      | _ => other := other + 1
      for a in ← collectAxioms c do
        used := used.insert a
        unless ok.contains a do bad := bad.push c
    IO.println s!"{mod}: theorems {thms} definitions {defs} other {other} flagged {bad} axioms {used.toList}"
    unless bad.isEmpty do throwError "unexpected declaration or axiom in {mod}"
