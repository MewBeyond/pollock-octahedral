module

public import Pollock.Batch.Four27
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 62350700084 to 64657567283. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour28 2097152 13500000000 62350700084 64657567283)
