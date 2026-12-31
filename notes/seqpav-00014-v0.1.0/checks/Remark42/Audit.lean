import Controls
import Lean.Util.CollectAxioms

/-! Axioms of every project constant, then what the new exports rest on. -/

open Lean

def reach (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some c := env.checked.get.find? n then
        for x in c.type.getUsedConstants do todo := x :: todo
        if let some v := c.value? (allowOpaque := true) then
          for x in v.getUsedConstants do todo := x :: todo
        if let .inductInfo i := c then todo := i.ctors ++ todo
  return seen

#eval show CoreM Unit from do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  for (mod, i) in env.header.moduleNames.zipIdx do
    unless (`Aporilume).isPrefixOf mod || mod ∈ [`Expected, `Bridge, `Controls] do continue
    let mut n := 0
    let mut bad : Array Name := #[]
    for c in env.header.moduleData[i]!.constNames do
      n := n + 1
      match env.checked.get.find? c with
      | some (.axiomInfo _) | some (.opaqueInfo _) | none => bad := bad.push c
      | some (.defnInfo d) =>
        -- the compiler's helper for a recursive definition in the check modules, not used by any proof
        if d.safety != .safe && !(mod ∈ [`Expected, `Bridge] && c.getString! == "_unsafe_rec") then bad := bad.push c
      | _ => pure ()
      for a in ← collectAxioms c do unless ok.contains a do bad := bad.push c
    IO.println s!"{mod}: {n} constants, flagged {bad}"
    unless bad.isEmpty do throwError "unexpected declaration or axiom in {mod}"

open Aporilume.SeqPAV.Cap in
#eval show CoreM Unit from do
  let env ← getEnv
  let old := [``conversionS, ``conversionR, ``theoremS, ``theoremR, ``improve, ``spread, ``separation,
    ``eligible, ``from_conversion, ``Bands, ``Bands.large, ``Bands.removal, ``productPop, ``factor]
  for r in [``Variable.chooseBase, ``Variable.bounds, ``Variable.conversion, ``Variable.uniform,
      ``Variable.strict, ``Variable.twoFive, ``Variable.four, ``Variable.recoverS] do
    let s := reach env [r]
    IO.println s!"{r}: {s.size} constants; uses of the fixed-ratio proof: {old.filter s.contains}"
  let need := [``project, ``copies, ``marker, ``liftPop, ``Variable.makePartition, ``Variable.productPop,
    ``Variable.Partition.removal, ``Variable.Partition.repaired]
  IO.println s!"conversion uses each construction step: {need.all (reach env [``Variable.conversion]).contains}"

#print axioms Remark42.choice
#print axioms Remark42.range
#print axioms Remark42.conversion
#print axioms Remark42.genuine
#print axioms Remark42.bound
#print axioms Remark42.strict
#print axioms Remark42.numbers
#print axioms Remark42.recover
#print axioms Remark42.edges
