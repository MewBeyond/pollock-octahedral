module

public import Pollock.Batch.Four04
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 9292754484 to 11599621683. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour05 2097152 13500000000 9292754484 11599621683)
