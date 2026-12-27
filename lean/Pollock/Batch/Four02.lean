module

public import Pollock.Batch.Four01
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 2372152884 to 4679020083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour02 2097152 13500000000 2372152884 4679020083)
