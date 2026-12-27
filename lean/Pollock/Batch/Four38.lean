module

public import Pollock.Batch.Four37
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 85419372084 to 87726239283. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour38 2097152 13500000000 85419372084 87726239283)
