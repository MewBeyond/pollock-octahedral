module

public import Pollock.Batch.Four17
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 39282028084 to 41588895283. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour18 2097152 13500000000 39282028084 41588895283)
