module

public import Pollock.Batch.Four40
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 92339973684 to 94646840883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour41 2097152 13500000000 92339973684 94646840883)
