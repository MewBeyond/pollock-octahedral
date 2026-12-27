module

public import Pollock.Batch.Four14
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 32361426484 to 34668293683. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour15 2097152 13500000000 32361426484 34668293683)
