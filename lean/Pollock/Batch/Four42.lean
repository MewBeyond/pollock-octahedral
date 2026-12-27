module

public import Pollock.Batch.Four41
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 94646840884 to 96953708083. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour42 2097152 13500000000 94646840884 96953708083)
