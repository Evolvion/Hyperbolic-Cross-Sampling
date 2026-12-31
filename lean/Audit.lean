import HyperbolicCross
import Lean

/-! Audit the actual declarations in every imported project module. This
also covers private proofs, generated declarations and definitions used to
state the results. The replay script cross-checks this output against the
source tree and counts the explicitly named theorem and lemma statements. -/

open Lean

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  let mut publicProofs := 0
  let mut declarations := 0
  let mut modules := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`HyperbolicCross).isPrefixOf mod do continue
    modules := modules + 1
    IO.println s!"MODULE {mod}"
    for ci in md.constants do
      let name := ci.name
      if ci.isAxiom then throwError "local axiom {name}"
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      declarations := declarations + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} uses unexpected axiom {ax}"
        unless used.contains ax do used := used.push ax
      if ci.isTheorem && !isPrivateName name && !name.isInternal && !name.hasMacroScopes then
        publicProofs := publicProofs + 1
        IO.println s!"PROOF {name}"
  if publicProofs == 0 then throwError "no project proofs found"
  IO.println s!"Audited {declarations} declarations in {modules} modules."
  IO.println s!"Axioms used: {used.toList}"
