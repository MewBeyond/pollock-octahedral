module

public import Pollock.Batch.Four26
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 60043832884 to 62350700083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour27 2097152 13500000000 60043832884 62350700083)
