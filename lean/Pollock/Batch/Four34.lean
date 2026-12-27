module

public import Pollock.Batch.Four33
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 76191903284 to 78498770483. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour34 2097152 13500000000 76191903284 78498770483)
