module

public import Pollock.Batch.Four20
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 46202629684 to 48509496883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour21 2097152 13500000000 46202629684 48509496883)
