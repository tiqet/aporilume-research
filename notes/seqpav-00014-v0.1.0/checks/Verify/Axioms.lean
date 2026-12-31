import Controls
import Lean.Util.CollectAxioms

/-! Every constant of the new modules, private ones included, and every constant of these checks. -/

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  for (mod, i) in env.header.moduleNames.zipIdx do
    unless (`Aporilume).isPrefixOf mod || [`Expected, `Bridge, `Controls].contains mod do continue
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

#print axioms Verify.lemma21
#print axioms Verify.conversion_S
#print axioms Verify.conversion_R
#print axioms Verify.theorem12_S
#print axioms Verify.theorem12_R
#print axioms Verify.eligible_R
#print axioms Verify.separation
#print axioms Verify.nonAttained_univ
#print axioms Verify.sequenceClaim
#print axioms Verify.increasing
#print axioms Verify.harmonic_needed
#print axioms Verify.positive_cap_needed
#print axioms Verify.gap_one
#print axioms Verify.two_1675
#print axioms Verify.removal_breaks_order
