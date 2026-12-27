module

public import Pollock.Batch.Four21
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 48509496884 to 50816364083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour22 2097152 13500000000 48509496884 50816364083)
