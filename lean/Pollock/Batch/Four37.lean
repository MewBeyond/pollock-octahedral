module

public import Pollock.Batch.Four36
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 83112504884 to 85419372083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour37 2097152 13500000000 83112504884 85419372083)
