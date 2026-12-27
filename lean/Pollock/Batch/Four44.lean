module

public import Pollock.Batch.Four43
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 99260575284 to 100000000000. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour44 2097152 13500000000 99260575284 100000000000)
