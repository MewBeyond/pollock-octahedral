module

public import Pollock.Batch.Four30
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 69271301684 to 71578168883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour31 2097152 13500000000 69271301684 71578168883)
