module

public import Pollock.Batch.Four31
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 71578168884 to 73885036083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour32 2097152 13500000000 71578168884 73885036083)
