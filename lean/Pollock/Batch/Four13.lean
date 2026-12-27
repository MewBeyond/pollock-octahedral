module

public import Pollock.Batch.Four12
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 27747692084 to 30054559283. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour13 2097152 13500000000 27747692084 30054559283)
