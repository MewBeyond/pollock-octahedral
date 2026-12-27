module

public import Pollock.Batch.Four09
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 20827090484 to 23133957683. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour10 2097152 13500000000 20827090484 23133957683)
