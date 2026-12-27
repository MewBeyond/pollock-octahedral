module

public import Pollock.Batch.Four29
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 66964434484 to 69271301683. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour30 2097152 13500000000 66964434484 69271301683)
