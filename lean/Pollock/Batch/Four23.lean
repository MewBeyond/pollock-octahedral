module

public import Pollock.Batch.Four22
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 50816364084 to 53123231283. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour23 2097152 13500000000 50816364084 53123231283)
