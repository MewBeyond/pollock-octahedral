module

public import Pollock.Batch.Four24
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 55430098484 to 57736965683. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour25 2097152 13500000000 55430098484 57736965683)
