import Lean
import Pollock
import Pollock.Conditional
import Pollock.Companion
import Pollock.Gram.Result
import Pollock.Switch.Result
import Pollock.Table.Individual
import Pollock.Moment.Result

/-! Check every declaration visible from project modules, including all
    the generated tile theorems. The module list is also compared with
    the source tree by the verification script. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  let mut modules : Nat := 0
  let mut faults : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`Pollock).isPrefixOf modName do continue
    modules := modules + 1
    let mut localCount : Nat := 0
    for item in data.constants do
      total := total + 1
      if item.isTheorem then
        proofs := proofs + 1
        localCount := localCount + 1
      let deps ← collectAxioms item.name
      if item.isAxiom || deps.any (fun n => !allowed.contains n) then
        if faults < 12 then logError m!"unexpected dependency in {item.name} {deps}"
        faults := faults + 1
    IO.println s!"MODULE {modName} {data.constants.size} {localCount}"
  if faults != 0 || proofs == 0 then throwError m!"audit failed ({faults} forbidden declarations)"
  IO.println s!"PASS modules={modules} declarations={total} theorems={proofs}"
