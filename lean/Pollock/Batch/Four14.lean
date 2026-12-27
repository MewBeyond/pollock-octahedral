module

public import Pollock.Batch.Four13
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 30054559284 to 32361426483. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour14 2097152 13500000000 30054559284 32361426483)
