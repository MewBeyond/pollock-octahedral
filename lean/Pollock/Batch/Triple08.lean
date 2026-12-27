module

public import Pollock.Batch.Triple07
meta import Pollock.StrictBuilder

/-! Positive three-term supports for tile indices 1505 through 1895. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeTriples `Pollock.batch 2097152 2600000000 13500000000 1505 1896)
