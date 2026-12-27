module

public import Pollock.Batch.Triple09
meta import Pollock.StrictBuilder

/-! Positive three-term supports for tile indices 2411 through 3060. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM (Pollock.StrictBuilder.makeTriples `Pollock.batch 2097152 2600000000 13500000000 2411 3061)
