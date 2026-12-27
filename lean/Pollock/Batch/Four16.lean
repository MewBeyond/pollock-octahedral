module

public import Pollock.Batch.Four15
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 34668293684 to 36975160883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour16 2097152 13500000000 34668293684 36975160883)
