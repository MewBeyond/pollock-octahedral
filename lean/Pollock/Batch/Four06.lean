module

public import Pollock.Batch.Four05
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 11599621684 to 13906488883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour06 2097152 13500000000 11599621684 13906488883)
