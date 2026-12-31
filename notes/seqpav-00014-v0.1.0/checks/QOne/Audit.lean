import Controls
import Aporilume.SeqPAV.Variable
import Lean.Util.CollectAxioms

/-! Every constant of the project modules and of the check modules, then every export of the ten new modules,
then what the final theorem rests on. -/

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

def allowed := [``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  let env ← getEnv
  let mut total := 0
  for (mod, i) in env.header.moduleNames.zipIdx do
    unless (`Aporilume).isPrefixOf mod || mod ∈ [`Expected, `Derive, `Controls] do continue
    let mut bad : Array Name := #[]
    let names := env.header.moduleData[i]!.constNames
    for c in names do
      match env.checked.get.find? c with
      | some (.axiomInfo _) | some (.opaqueInfo _) | none => bad := bad.push c
      | some (.defnInfo d) => if d.safety != .safe then bad := bad.push c
      | _ => pure ()
      for a in ← collectAxioms c do unless allowed.contains a do bad := bad.push c
    total := total + names.size
    IO.println s!"{mod}: {names.size} constants, flagged {bad}"
    unless bad.isEmpty do throwError "unexpected declaration or axiom in {mod}"
  IO.println s!"total {total}"

#eval show CoreM Unit from do
  let env ← getEnv
  for (mod, i) in env.header.moduleNames.zipIdx do
    unless (`Aporilume.SeqPAV).isPrefixOf mod && (mod.getString!.startsWith "Q1") do continue
    let mut out : Array String := #[]
    for c in env.header.moduleData[i]!.constNames do
      if isPrivateName c || c.isInternalDetail then continue
      let ax := (← collectAxioms c).toList.map toString |>.mergeSort
      let short := (c.replacePrefix `Aporilume.SeqPAV.Cap.Q1 .anonymous).toString
      out := out.push s!"{short} {ax}"
    IO.println s!"## {mod}: {out.size} exports"
    for l in out.qsort (· < ·) do IO.println l

open Aporilume.SeqPAV Aporilume.SeqPAV.Cap in
#eval show CoreM Unit from do
  let env ← getEnv
  let s := reach env [``Q1.conversion]
  let use := [``copies, ``marker, ``Pop.cut, ``liftPop, ``transport, ``Q1.Cuts.exchange, ``Q1.Cuts.productPop,
    ``Q1.Cuts.removal, ``Q1.Cuts.repaired, ``Q1.Cuts.denominator, ``Q1.Cuts.factor_bound]
  IO.println s!"conversion: {s.size} constants, every construction step used: {use.all s.contains}"
  let old := [``Bands, ``Cap.productPop, ``improve, ``spread, ``conversionS, ``theoremS, ``factor, ``Variable.Partition,
    ``Variable.productPop, ``Variable.epsilon, ``Variable.delta, ``Variable.conversion, ``uniform_two]
  IO.println s!"geometric or fixed-base results used: {old.filter s.contains}"

#print axioms QOne.repair
#print axioms QOne.removal
#print axioms QOne.factor
#print axioms QOne.ordinal
#print axioms QOne.guarantee
#print axioms QOne.twoValid
#print axioms QOne.controls
#print axioms QOne.examples
#print axioms QOne.law_eq
#print axioms QOne.solo_converted
#check @QOne.guarantee
#check @Aporilume.SeqPAV.Cap.Q1.conversion
