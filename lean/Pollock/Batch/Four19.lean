module

public import Pollock.Batch.Four18
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 41588895284 to 43895762483. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour19 2097152 13500000000 41588895284 43895762483)
