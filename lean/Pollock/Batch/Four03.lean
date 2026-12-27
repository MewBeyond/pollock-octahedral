module

public import Pollock.Batch.Four02
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 4679020084 to 6985887283. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour03 2097152 13500000000 4679020084 6985887283)
