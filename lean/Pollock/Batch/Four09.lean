module

public import Pollock.Batch.Four08
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 18520223284 to 20827090483. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour09 2097152 13500000000 18520223284 20827090483)
