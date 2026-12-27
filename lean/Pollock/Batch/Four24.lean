module

public import Pollock.Batch.Four23
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 53123231284 to 55430098483. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour24 2097152 13500000000 53123231284 55430098483)
