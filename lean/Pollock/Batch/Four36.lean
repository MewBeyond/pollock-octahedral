module

public import Pollock.Batch.Four35
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 80805637684 to 83112504883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour36 2097152 13500000000 80805637684 83112504883)
