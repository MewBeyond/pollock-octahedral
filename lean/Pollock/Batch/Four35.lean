module

public import Pollock.Batch.Four34
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 78498770484 to 80805637683. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour35 2097152 13500000000 78498770484 80805637683)
