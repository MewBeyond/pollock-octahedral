module

public import Pollock.Batch.Four39
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 90033106484 to 92339973683. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour40 2097152 13500000000 90033106484 92339973683)
