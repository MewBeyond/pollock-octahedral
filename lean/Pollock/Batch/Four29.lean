module

public import Pollock.Batch.Four28
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 64657567284 to 66964434483. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour29 2097152 13500000000 64657567284 66964434483)
