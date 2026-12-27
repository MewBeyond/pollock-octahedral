module

public import Pollock.Batch.Four03
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 6985887284 to 9292754483. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour04 2097152 13500000000 6985887284 9292754483)
