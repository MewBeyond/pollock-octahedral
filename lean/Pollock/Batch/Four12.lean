module

public import Pollock.Batch.Four11
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 25440824884 to 27747692083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour12 2097152 13500000000 25440824884 27747692083)
