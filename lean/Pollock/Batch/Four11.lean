module

public import Pollock.Batch.Four10
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 23133957684 to 25440824883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour11 2097152 13500000000 23133957684 25440824883)
