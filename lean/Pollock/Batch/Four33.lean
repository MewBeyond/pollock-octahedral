module

public import Pollock.Batch.Four32
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 73885036084 to 76191903283. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour33 2097152 13500000000 73885036084 76191903283)
