module

public import Pollock.Batch.Four06
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 13906488884 to 16213356083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour07 2097152 13500000000 13906488884 16213356083)
