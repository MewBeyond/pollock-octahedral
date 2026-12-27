module

public import Pollock.Batch.Triple14
meta import Pollock.StrictBuilder

/-! A closed positive four-term interval from 65285684 to 2372152883. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeInterval `Pollock.batch `Pollock.batchFour01 2097152 13500000000 65285684 2372152883)
