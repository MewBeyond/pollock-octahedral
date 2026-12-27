module

public import Pollock.Batch.Four07
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 16213356084 to 18520223283. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour08 2097152 13500000000 16213356084 18520223283)
