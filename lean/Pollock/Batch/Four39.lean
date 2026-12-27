module

public import Pollock.Batch.Four38
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 87726239284 to 90033106483. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour39 2097152 13500000000 87726239284 90033106483)
