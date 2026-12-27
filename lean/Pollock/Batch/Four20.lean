module

public import Pollock.Batch.Four19
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 43895762484 to 46202629683. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour20 2097152 13500000000 43895762484 46202629683)
