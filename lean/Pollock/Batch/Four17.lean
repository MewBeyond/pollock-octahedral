module

public import Pollock.Batch.Four16
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 36975160884 to 39282028083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour17 2097152 13500000000 36975160884 39282028083)
