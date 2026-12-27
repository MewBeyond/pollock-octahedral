module

public import Pollock.Batch.Four25
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 57736965684 to 60043832883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour26 2097152 13500000000 57736965684 60043832883)
